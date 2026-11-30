import streamlit as st
import pandas as pd
import json, time, random, sqlite3, hashlib, re
from datetime import datetime
from difflib import SequenceMatcher
from collections import Counter
from Crypto.Hash import keccak
from blake3 import blake3
from solcx import install_solc, set_solc_version, compile_source
from web3 import Web3, EthereumTesterProvider

# ==============================================================================
# PAGE CONFIGURATION
# ==============================================================================
st.set_page_config(
    page_title="Blockchain Log Integrity Verification System",
    page_icon="🛡️",
    layout="wide"
)

# ==============================================================================
# CORE CRYPTOGRAPHIC & PIPELINE FUNCTIONS (MODULES 1–5)
# ==============================================================================
GENESIS = "00" * 32
SALT_BYTES = 16
TRUNCATE_K = 5

STEP_LABELS = [
    "1️⃣ Ingestion & All 3 Hashes (SHA-256 / Keccak / BLAKE3)",
    "2️⃣ EVM Smart Contract Anchoring",
    "3️⃣ Attack Simulation & Audit",
    "4️⃣ Dual O(log N) Inclusion Proof"
]

def keccak256(data: bytes) -> bytes:
    h = keccak.new(digest_bits=256)
    h.update(data)
    return h.digest()

def blake3_256(data: bytes) -> bytes:
    return blake3(data).digest()

# --- Module 1: Ingestion ---
def detect_target_column(df: pd.DataFrame) -> str:
    cols = list(df.columns)
    for preferred in ("Content", "content", "Message", "message", "Msg", "msg", "Log", "log"):
        if preferred in cols:
            return preferred
    lower_map = {c.lower(): c for c in cols}
    for preferred in ("content", "message", "msg", "log", "description", "details"):
        if preferred in lower_map:
            return lower_map[preferred]
    return max(cols, key=lambda c: df[c].astype(str).str.len().mean())

def ingest_dataframe(df: pd.DataFrame, seed: int = 42):
    df = df.astype(str).fillna("")
    csv_cols = list(df.columns)
    sql_cols = [f"c{i}" for i in range(len(csv_cols))]
    target_col = detect_target_column(df)
    rng = random.Random(seed)
    records = []
    for idx, row in df.iterrows():
        rec = {col: row[col] for col in csv_cols}
        rec["record_index"] = int(idx)
        rec["salt_hex"] = rng.randbytes(SALT_BYTES).hex()
        records.append(rec)
    return df, records, csv_cols, sql_cols, target_col

# --- Module 2: Centralized Baseline (SHA-256) ---
def sha256_canonical_payload(fields, csv_cols) -> bytes:
    return json.dumps(dict(zip(csv_cols, fields)), ensure_ascii=False, separators=(",", ":")).encode("utf-8")

def sha256_entry_hash_hex(fields, csv_cols) -> str:
    return hashlib.sha256(sha256_canonical_payload(fields, csv_cols)).hexdigest()

def sha256_chain_next(prev_hex: str, entry_hex: str) -> str:
    return hashlib.sha256(bytes.fromhex(prev_hex) + bytes.fromhex(entry_hex)).hexdigest()

def sha256_merkle_root(leaves) -> bytes:
    if not leaves:
        return b""
    level = list(leaves)
    while len(level) > 1:
        nxt = [hashlib.sha256(level[i] + level[i + 1]).digest() for i in range(0, len(level) - 1, 2)]
        if len(level) % 2 == 1:
            nxt.append(level[-1])
        level = nxt
    return level[0]

def setup_central_baseline(records, csv_cols, sql_cols):
    conn = sqlite3.connect(":memory:", check_same_thread=False)
    col_defs = ", ".join(f"{sc} TEXT" for sc in sql_cols)
    conn.executescript(f"""
        CREATE TABLE logs (idx INTEGER PRIMARY KEY, {col_defs}, entry_hash TEXT, prev_hash TEXT, chain_hash TEXT);
        CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT);
    """)
    insert_sql = f"INSERT INTO logs VALUES ({','.join(['?'] * (len(sql_cols) + 4))})"
    prev = GENESIS
    entry_hashes = []
    entry_hex_list = []
    chain_hex_list = []
    for pos, rec in enumerate(records):
        fields = tuple(rec[c] for c in csv_cols)
        e = sha256_entry_hash_hex(fields, csv_cols)
        c = sha256_chain_next(prev, e)
        conn.execute(insert_sql, (pos, *fields, e, prev, c))
        entry_hashes.append(bytes.fromhex(e))
        entry_hex_list.append(e)
        chain_hex_list.append(c)
        prev = c
    
    root_hex = sha256_merkle_root(entry_hashes).hex()
    meta = {"count": str(len(records)), "head_hash": prev, "merkle_root": root_hex}
    conn.executemany("INSERT OR REPLACE INTO meta VALUES (?,?)", list(meta.items()))
    conn.commit()
    
    anchor = {
        "algorithm": "SHA-256 (Centralized Chain)",
        "count": len(records),
        "head_hash": prev,
        "merkle_root": root_hex,
        "sealed_at_unix": int(time.time())
    }
    return conn, anchor, entry_hex_list, chain_hex_list

def verify_central(conn, anchor, csv_cols, sql_cols, mode="anchored"):
    t0 = time.perf_counter()
    row_sql = f"SELECT idx, {', '.join(sql_cols)}, entry_hash, prev_hash, chain_hash FROM logs ORDER BY idx"
    rows = conn.execute(row_sql).fetchall()
    flagged, reasons = set(), Counter()
    prev, entry_hashes = GENESIS, []
    n_fields = len(csv_cols)

    for pos, r in enumerate(rows):
        idx = r[0]
        fields = r[1:1 + n_fields]
        s_entry, s_prev, s_chain = r[1 + n_fields], r[2 + n_fields], r[3 + n_fields]
        e = sha256_entry_hash_hex(fields, csv_cols)
        c = sha256_chain_next(prev, e)
        if idx != pos:     flagged.add(pos); reasons["index_gap"] += 1
        if s_entry != e:   flagged.add(pos); reasons["entry_hash_mismatch"] += 1
        if s_prev != prev: flagged.add(pos); reasons["prev_link_broken"] += 1
        if s_chain != c:   flagged.add(pos); reasons["chain_hash_mismatch"] += 1
        entry_hashes.append(bytes.fromhex(e))
        prev = c

    count, head, root = len(rows), prev, sha256_merkle_root(entry_hashes).hex()
    tampered = bool(flagged)

    if mode in ("chain_merkle_local", "anchored"):
        meta = dict(conn.execute("SELECT key, value FROM meta").fetchall())
        if str(count) != meta.get("count"): tampered = True; reasons["local_count_mismatch"] += 1
        if head != meta.get("head_hash"):   tampered = True; reasons["local_head_mismatch"] += 1
        if root != meta.get("merkle_root"): tampered = True; reasons["local_merkle_root_mismatch"] += 1

    if mode == "anchored":
        if count != anchor["count"]:             tampered = True; reasons["anchor_count_mismatch"] += 1
        if head != anchor["head_hash"]:          tampered = True; reasons["anchor_head_mismatch"] += 1
        if root != anchor["merkle_root"]:        tampered = True; reasons["anchor_merkle_root_mismatch"] += 1

    return {
        "tampered": tampered,
        "reasons": dict(reasons),
        "t_ms": (time.perf_counter() - t0) * 1000
    }

# --- Module 3: Dual-Hash Salted Merkle Tree (Keccak-256 & BLAKE3) ---
def canonical_record_payload(record: dict, csv_cols) -> bytes:
    fields = [str(record[c]) for c in csv_cols] + [str(record["salt_hex"])]
    return json.dumps(fields, ensure_ascii=False, separators=(",", ":")).encode("utf-8")

def hash_record(record: dict, csv_cols, hash_fn) -> bytes:
    return hash_fn(canonical_record_payload(record, csv_cols))

def build_merkle_tree(leaf_hashes, hash_fn):
    levels = [list(leaf_hashes)]
    while len(levels[-1]) > 1:
        current = levels[-1]
        next_level = []
        for i in range(0, len(current), 2):
            left = current[i]
            right = current[i + 1] if i + 1 < len(current) else current[i]
            next_level.append(hash_fn(left + right))
        levels.append(next_level)
    return levels

def generate_merkle_proof(tree, leaf_index):
    proof = []
    index = leaf_index
    for level in tree[:-1]:
        if index % 2 == 0:
            sibling_index = index + 1 if index + 1 < len(level) else index
            proof.append(("right", level[sibling_index].hex()))
        else:
            sibling_index = index - 1
            proof.append(("left", level[sibling_index].hex()))
        index //= 2
    return proof

def verify_merkle_proof(leaf_hash, proof, trusted_root: bytes, hash_fn) -> bool:
    current = leaf_hash
    for side, sibling_hex in proof:
        sibling = bytes.fromhex(sibling_hex)
        current = hash_fn(sibling + current) if side == "left" else hash_fn(current + sibling)
    return current == trusted_root

# --- Helper: Similarity & Multi-Vector Combination Attack Analyzer for Tab 3 ---
def compute_string_similarity(a: str, b: str) -> float:
    if not a and not b:
        return 100.0
    if not a or not b:
        return 0.0
    return SequenceMatcher(None, a, b).ratio() * 100.0

def is_hex_digest(val: str) -> bool:
    clean = val.strip().removeprefix("0x").removeprefix("0X")
    return bool(re.fullmatch(r"[0-9a-fA-F]{64}", clean))

def get_record_field_value(ing: dict, idx: int, data_type: str) -> str:
    n_records = len(ing["records"])
    if idx < 0 or idx >= n_records:
        return ""
    if data_type == "Plaintext":
        return str(ing["records"][idx][ing["target_col"]])
    elif data_type == "SHA-256 Hash":
        return ing["sha_entry_hexes"][idx]
    elif data_type == "Keccak-256 Hash":
        return ing["k_leaves"][idx].hex()
    else:  # BLAKE3 Hash
        return ing["b_leaves"][idx].hex()

def find_closest_record(query_str: str, ing: dict, mode: str):
    """Find the most similar record in the ingested dataset by plaintext or hash."""
    best_idx = 0
    best_score = -1.0
    best_ref = ""
    target_col = ing["target_col"]
    clean_q = query_str.strip().removeprefix("0x").removeprefix("0X")

    for idx, r in enumerate(ing["records"]):
        if mode == "Plaintext":
            ref_val = str(r[target_col])
            score = compute_string_similarity(query_str, ref_val)
        elif mode == "SHA-256 Hash":
            ref_val = ing["sha_entry_hexes"][idx]
            score = compute_string_similarity(clean_q.lower(), ref_val.lower())
        elif mode == "Keccak-256 Hash":
            ref_val = ing["k_leaves"][idx].hex()
            score = compute_string_similarity(clean_q.lower(), ref_val.lower())
        else:  # BLAKE3 Hash
            ref_val = ing["b_leaves"][idx].hex()
            score = compute_string_similarity(clean_q.lower(), ref_val.lower())

        if score > best_score:
            best_score = score
            best_idx = idx
            best_ref = ref_val

    return best_idx, best_score, best_ref

def extract_char_edit_vectors(reference: str, tampered: str) -> list[str]:
    """
    Decompose exact character-level differences into primitive vectors:
    - Modification (in-place character replacement)
    - Insertion (+N characters added)
    - Deletion (-M characters removed)
    """
    matcher = SequenceMatcher(None, reference, tampered)
    inserted = 0
    deleted = 0
    modified = 0

    for tag, i1, i2, j1, j2 in matcher.get_opcodes():
        if tag == "insert":
            inserted += (j2 - j1)
        elif tag == "delete":
            deleted += (i2 - i1)
        elif tag == "replace":
            orig_span = i2 - i1
            new_span = j2 - j1
            overlap = min(orig_span, new_span)
            modified += overlap
            if new_span > orig_span:
                inserted += (new_span - orig_span)
            elif orig_span > new_span:
                deleted += (orig_span - new_span)

    vectors = []
    if modified > 0:
        vectors.append(f"Modification ({modified} char{'s' if modified > 1 else ''})")
    if inserted > 0:
        vectors.append(f"Insertion (+{inserted} char{'s' if inserted > 1 else ''})")
    if deleted > 0:
        vectors.append(f"Deletion (-{deleted} char{'s' if deleted > 1 else ''})")
    return vectors

def classify_attack_comprehensive(
    original_val: str,
    user_payload: str,
    target_idx: int,
    closest_idx: int,
    sim_pct: float,
    closest_ref: str,
    is_hash_mode: bool,
    hash_algo_label: str
):
    """
    Automatically detect single or multi-vector combination attacks:
    - Pure Insertion / Deletion / Modification / Reordering
    - Combination of Modification + Deletion, Modification + Insertion, Insertion + Deletion,
      Modification + Insertion + Deletion
    - Reordering + Modification / Insertion / Deletion
    """
    if user_payload == original_val:
        return False, False, "Authentic (No Tampering)"

    prefix = "Hash " if is_hash_mode else ""
    algo_tag = f" [{hash_algo_label}]" if is_hash_mode else ""

    if user_payload == "" and len(original_val) > 0:
        return True, False, f"{prefix}Full Deletion Attack{algo_tag} (All {len(original_val)} chars wiped on Record #{target_idx})"

    sim_to_own = compute_string_similarity(user_payload, original_val)
    is_cross_record_reordering = (
        closest_idx != target_idx
        and (sim_pct == 100.0 or (sim_pct >= 75.0 and sim_pct > sim_to_own + 15.0))
    )

    if is_cross_record_reordering:
        if sim_pct == 100.0:
            return (
                True,
                True,
                f"{prefix}Reordering Attack{algo_tag} (Record #{closest_idx} swapped into #{target_idx})"
            )
        vectors = [f"Reordering (from Record #{closest_idx})"] + extract_char_edit_vectors(closest_ref, user_payload)
        return (
            True,
            True,
            f"{prefix}Combination Attack{algo_tag}: {' + '.join(vectors)} on Record #{target_idx}"
        )

    vectors = extract_char_edit_vectors(original_val, user_payload)
    if len(vectors) > 1:
        return (
            True,
            False,
            f"{prefix}Combination Attack{algo_tag}: {' + '.join(vectors)} on Record #{target_idx}"
        )
    elif len(vectors) == 1:
        return (
            True,
            False,
            f"{prefix}{vectors[0]} Attack{algo_tag} on Record #{target_idx}"
        )

    return True, False, f"{prefix}Tampering Attack{algo_tag} on Record #{target_idx}"

# --- Helper: Build Downloadable Export Payloads (JSON & CSV, Combined & Separate) ---
def build_export_bundles(ing: dict):
    records = ing["records"]
    csv_cols = ing["csv_cols"]

    combined_records_json = []
    sha_records_json = []
    keccak_records_json = []
    blake3_records_json = []

    combined_rows_csv = []
    sha_rows_csv = []
    keccak_rows_csv = []
    blake3_rows_csv = []

    sha_meta = ing["central_anchor"]
    k_meta = ing["k_meta"]
    b_meta = ing["b_meta"]

    for idx, r in enumerate(records):
        plaintext_obj = {col: r[col] for col in csv_cols}
        sha_entry = ing["sha_entry_hexes"][idx]
        sha_chain = ing["sha_chain_hexes"][idx]
        k_hex = ing["k_leaves"][idx].hex()
        b_hex = ing["b_leaves"][idx].hex()

        combined_records_json.append({
            "record_index": r["record_index"],
            "original_plaintext": plaintext_obj,
            "salt_hex": r["salt_hex"],
            "hashed_outputs": {
                "sha256_entry_hash": sha_entry,
                "sha256_chain_hash": sha_chain,
                "keccak256_leaf_hash": k_hex,
                "blake3_leaf_hash": b_hex
            }
        })

        sha_records_json.append({
            "record_index": r["record_index"],
            "original_plaintext": plaintext_obj,
            "hashed_output": {
                "sha256_entry_hash": sha_entry,
                "sha256_chain_hash": sha_chain
            }
        })

        keccak_records_json.append({
            "record_index": r["record_index"],
            "original_plaintext": plaintext_obj,
            "salt_hex": r["salt_hex"],
            "hashed_output": {
                "keccak256_leaf_hash": k_hex
            }
        })

        blake3_records_json.append({
            "record_index": r["record_index"],
            "original_plaintext": plaintext_obj,
            "salt_hex": r["salt_hex"],
            "hashed_output": {
                "blake3_leaf_hash": b_hex
            }
        })

        combined_rows_csv.append({
            "record_index": r["record_index"],
            **plaintext_obj,
            "salt_hex": r["salt_hex"],
            "sha256_entry_hash": sha_entry,
            "sha256_chain_hash": sha_chain,
            "keccak256_leaf_hash": k_hex,
            "blake3_leaf_hash": b_hex,
            "meta_batch_count": sha_meta["count"],
            "meta_sha256_head_hash": sha_meta["head_hash"],
            "meta_sha256_merkle_root": sha_meta["merkle_root"],
            "meta_keccak256_merkle_root": k_meta["merkle_root"],
            "meta_blake3_merkle_root": b_meta["merkle_root"],
            "meta_tree_height": k_meta["tree_height"],
            "meta_sealed_at_unix": sha_meta["sealed_at_unix"]
        })

        sha_rows_csv.append({
            "record_index": r["record_index"],
            **plaintext_obj,
            "sha256_entry_hash": sha_entry,
            "sha256_chain_hash": sha_chain,
            "meta_algorithm": sha_meta["algorithm"],
            "meta_batch_count": sha_meta["count"],
            "meta_head_hash": sha_meta["head_hash"],
            "meta_merkle_root": sha_meta["merkle_root"],
            "meta_sealed_at_unix": sha_meta["sealed_at_unix"]
        })

        keccak_rows_csv.append({
            "record_index": r["record_index"],
            **plaintext_obj,
            "salt_hex": r["salt_hex"],
            "keccak256_leaf_hash": k_hex,
            "meta_algorithm": k_meta["algorithm"],
            "meta_batch_count": k_meta["count"],
            "meta_merkle_root": k_meta["merkle_root"],
            "meta_tree_height": k_meta["tree_height"],
            "meta_computed_at_unix": k_meta["computed_at_unix"]
        })

        blake3_rows_csv.append({
            "record_index": r["record_index"],
            **plaintext_obj,
            "salt_hex": r["salt_hex"],
            "blake3_leaf_hash": b_hex,
            "meta_algorithm": b_meta["algorithm"],
            "meta_batch_count": b_meta["count"],
            "meta_merkle_root": b_meta["merkle_root"],
            "meta_tree_height": b_meta["tree_height"],
            "meta_computed_at_unix": b_meta["computed_at_unix"]
        })

    return {
        "JSON": {
            "combined": json.dumps({
                "metadata": {
                    "centralized_sha256": sha_meta,
                    "keccak256": k_meta,
                    "blake3": b_meta
                },
                "records": combined_records_json
            }, indent=2, ensure_ascii=False),
            "sha256": json.dumps({"metadata": sha_meta, "records": sha_records_json}, indent=2, ensure_ascii=False),
            "keccak256": json.dumps({"metadata": k_meta, "records": keccak_records_json}, indent=2, ensure_ascii=False),
            "blake3": json.dumps({"metadata": b_meta, "records": blake3_records_json}, indent=2, ensure_ascii=False),
            "ext": "json",
            "mime": "application/json"
        },
        "CSV": {
            "combined": pd.DataFrame(combined_rows_csv).to_csv(index=False),
            "sha256": pd.DataFrame(sha_rows_csv).to_csv(index=False),
            "keccak256": pd.DataFrame(keccak_rows_csv).to_csv(index=False),
            "blake3": pd.DataFrame(blake3_rows_csv).to_csv(index=False),
            "ext": "csv",
            "mime": "text/csv"
        }
    }

# --- Module 4: Local EVM Smart Contract ---
SOLIDITY_SOURCE = r'''
// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract LogRegistry {
    struct LogBatch {
        bytes32 merkleRoot;
        uint256 recordCount;
        uint256 timestamp;
        address submitter;
    }

    address public immutable owner;
    uint256 public totalBatches;
    mapping(uint256 => LogBatch) private batches;
    mapping(uint256 => bool) public batchExists;

    modifier onlyOwner() {
        require(msg.sender == owner, "Only owner");
        _;
    }

    constructor() {
        owner = msg.sender;
        totalBatches = 0;
    }

    function anchorRoot(uint256 batchId, bytes32 merkleRoot, uint256 recordCount) external onlyOwner {
        require(batchId > 0, "Invalid batch ID");
        require(!batchExists[batchId], "Batch already exists");
        require(merkleRoot != bytes32(0), "Empty root");
        require(recordCount > 0, "Empty batch");

        batches[batchId] = LogBatch(merkleRoot, recordCount, block.timestamp, msg.sender);
        batchExists[batchId] = true;
        totalBatches += 1;
    }

    function getBatch(uint256 batchId) external view returns (bytes32, uint256, uint256, address) {
        require(batchExists[batchId], "Batch not found");
        LogBatch memory batch = batches[batchId];
        return (batch.merkleRoot, batch.recordCount, batch.timestamp, batch.submitter);
    }
}
'''

@st.cache_resource
def init_evm():
    solc_version = "0.8.20"
    install_solc(solc_version)
    set_solc_version(solc_version)
    compiled = compile_source(SOLIDITY_SOURCE, output_values=["abi", "bin"])
    _, contract_interface = compiled.popitem()
    
    w3 = Web3(EthereumTesterProvider())
    owner = w3.eth.accounts[0]
    attacker = w3.eth.accounts[1]
    
    Contract = w3.eth.contract(abi=contract_interface["abi"], bytecode=contract_interface["bin"])
    tx_hash = Contract.constructor().transact({"from": owner})
    receipt = w3.eth.wait_for_transaction_receipt(tx_hash)
    contract = w3.eth.contract(address=receipt.contractAddress, abi=contract_interface["abi"])
    return w3, contract, owner, attacker, receipt.gasUsed

def get_next_available_batch_id(contract) -> int:
    candidate = contract.functions.totalBatches().call() + 1
    while contract.functions.batchExists(candidate).call():
        candidate += 1
    return candidate

# ==============================================================================
# NAVIGATION & SESSION STATE INITIALIZATION
# ==============================================================================
if "active_step" not in st.session_state:
    st.session_state["active_step"] = STEP_LABELS[0]

if "attack_history" not in st.session_state:
    st.session_state["attack_history"] = []

def go_to_step(step_index: int):
    st.session_state["active_step"] = STEP_LABELS[step_index]

# ==============================================================================
# STREAMLIT UI & INTERACTIVE WORKFLOW
# ==============================================================================
st.title("🛡️ Blockchain-Based Log Integrity Verification System")
st.markdown("End-to-end cryptographic pipeline comparing a **Centralized SHA-256 Baseline** against **Keccak-256** and **BLAKE3** Merkle trees anchored on an Ethereum smart contract.")

with st.spinner("Booting In-Memory Ethereum Virtual Machine (EVM) & Compiling Solidity Contract..."):
    w3, contract, owner, attacker_account, deploy_gas = init_evm()

with st.sidebar:
    st.header("⛓️ Local EVM & Crypto Engine")
    st.success("Connected (`eth-tester`)")
    st.code(f"Contract: {contract.address}\nOwner:    {owner[:10]}...\nAttacker: {attacker_account[:10]}...\nDeploy Gas: {deploy_gas:,}", language="text")
    st.divider()
    st.markdown("### Pipeline Progress")
    if "dataset_name" in st.session_state:
        st.write(f"📄 File: `{st.session_state['dataset_name']}`")
    st.write("✅ Step 1: Ingested" if "ingested" in st.session_state else "⬜ Step 1: Pending Ingestion")
    st.write("✅ Step 2: Anchored On-Chain" if "sealed" in st.session_state else "⬜ Step 2: Pending Anchor")
    st.write(f"📜 Logged Attacks: **{len(st.session_state['attack_history'])}**")
    st.divider()
    st.markdown("### Active Hash Pipelines")
    st.markdown("- **SHA-256:** Centralized SQLite baseline chain\n- **Keccak-256:** 256-bit EVM-native sponge hash\n- **BLAKE3:** 256-bit parallel Merkle-tree hash")

selected_step = st.radio(
    "Workflow Stage",
    STEP_LABELS,
    key="active_step",
    horizontal=True,
    label_visibility="collapsed"
)
st.divider()

# ------------------------------------------------------------------------------
# STEP 1: MODULE 1, 2 & 3 — INGESTION, BASELINE, ALL 3 HASHES & DOWNLOADS
# ------------------------------------------------------------------------------
if selected_step == STEP_LABELS[0]:
    st.subheader("Step 1: Ingest Logs, Compute All 3 Hash Pipelines & Export Results")
    col1, col2 = st.columns([2, 1])
    with col1:
        uploaded_file = st.file_uploader("Upload Structured Log CSV", type=["csv"])
    with col2:
        st.write("")
        st.write("")
        use_sample = st.button("Load Built-in Sample Logs (300 rows)", use_container_width=True)

    if uploaded_file is not None:
        file_sig = f"upload:{uploaded_file.name}:{uploaded_file.size}"
        if st.session_state.get("dataset_sig") != file_sig:
            st.session_state["raw_df"] = pd.read_csv(uploaded_file)
            st.session_state["dataset_sig"] = file_sig
            st.session_state["dataset_name"] = uploaded_file.name
            default_n = min(300, len(st.session_state["raw_df"]))
            st.session_state["batch_slider"] = default_n
            st.session_state["batch_text"] = str(default_n)
    elif use_sample:
        sample_data = [
            {"LineId": str(i+1), "Date": "Dec", "Day": "10", "Time": f"06:55:{i%60:02d}",
             "Component": "sshd", "Pid": str(24200 + i),
             "Content": f"Failed password for invalid user admin from 192.168.1.{i%255} port {4000+i} ssh2"}
            for i in range(300)
        ]
        st.session_state["raw_df"] = pd.DataFrame(sample_data)
        st.session_state["dataset_sig"] = "sample:300"
        st.session_state["dataset_name"] = "Built-in Sample Logs (300 rows)"
        st.session_state["batch_slider"] = 300
        st.session_state["batch_text"] = "300"

    if "raw_df" in st.session_state:
        raw_df = st.session_state["raw_df"]
        total_rows = len(raw_df)
        active_name = st.session_state.get("dataset_name", "Uploaded Dataset")

        if total_rows == 0:
            st.error("❌ The uploaded dataset is empty (0 rows). Please upload a valid CSV with at least 1 row.")
        else:
            st.info(f"📄 **Active Dataset in Memory:** `{active_name}` — **{total_rows:,}** total rows (valid ingestion range: **1** to **{total_rows:,}**).")

            def on_slider_change():
                st.session_state["batch_text"] = str(st.session_state["batch_slider"])

            def on_text_change():
                raw_txt = st.session_state["batch_text"].strip()
                try:
                    val = int(raw_txt)
                    if 1 <= val <= total_rows:
                        st.session_state["batch_slider"] = val
                except ValueError:
                    pass

            if "batch_slider" not in st.session_state:
                init_val = min(300, total_rows)
                st.session_state["batch_slider"] = init_val
                st.session_state["batch_text"] = str(init_val)
            else:
                st.session_state["batch_slider"] = max(1, min(int(st.session_state["batch_slider"]), total_rows))

            ctrl_col1, ctrl_col2 = st.columns([3, 1])
            with ctrl_col1:
                if total_rows > 1:
                    st.slider(
                        f"Select Batch Size ($N$) via Slider (1 – {total_rows:,})",
                        min_value=1,
                        max_value=total_rows,
                        key="batch_slider",
                        on_change=on_slider_change
                    )
                else:
                    st.info("Dataset has 1 row (`N = 1`).")
                    st.session_state["batch_slider"] = 1
                    st.session_state["batch_text"] = "1"

            with ctrl_col2:
                typed_input = st.text_input(
                    f"Or Type Exact Rows (1 – {total_rows:,})",
                    key="batch_text",
                    on_change=on_text_change
                )

            valid_batch_size = None
            validation_error = None
            try:
                parsed_n = int(typed_input.strip())
                if parsed_n < 1:
                    validation_error = f"❌ Invalid batch size (`{parsed_n}`): Number of rows must be **at least 1**."
                elif parsed_n > total_rows:
                    validation_error = f"❌ Invalid batch size (`{parsed_n:,}`): Exceeds maximum dataset size of **{total_rows:,}** rows."
                else:
                    valid_batch_size = parsed_n
            except ValueError:
                validation_error = f"❌ Invalid input (`{typed_input}`): Please enter a valid whole number between **1** and **{total_rows:,}**."

            if validation_error:
                st.error(validation_error)

            if st.button(
                "Ingest & Compute SHA-256, Keccak-256, and BLAKE3 Hashes",
                type="primary",
                disabled=(valid_batch_size is None)
            ):
                subset_df = raw_df.iloc[:valid_batch_size].copy()
                sealed_ts = int(time.time())
                
                df, records, csv_cols, sql_cols, target_col = ingest_dataframe(subset_df, seed=42)
                
                t_sha = time.perf_counter()
                central_conn, central_anchor, sha_entry_hexes, sha_chain_hexes = setup_central_baseline(records, csv_cols, sql_cols)
                sha_ms = (time.perf_counter() - t_sha) * 1000

                t_k = time.perf_counter()
                k_leaves = [hash_record(r, csv_cols, keccak256) for r in records]
                k_tree = build_merkle_tree(k_leaves, keccak256)
                k_root = k_tree[-1][0]
                k_ms = (time.perf_counter() - t_k) * 1000

                t_b = time.perf_counter()
                b_leaves = [hash_record(r, csv_cols, blake3_256) for r in records]
                b_tree = build_merkle_tree(b_leaves, blake3_256)
                b_root = b_tree[-1][0]
                b_ms = (time.perf_counter() - t_b) * 1000

                k_meta = {
                    "algorithm": "Keccak-256",
                    "count": len(records),
                    "merkle_root": k_root.hex(),
                    "tree_height": len(k_tree) - 1,
                    "salt_bytes": SALT_BYTES,
                    "computed_at_unix": sealed_ts
                }

                b_meta = {
                    "algorithm": "BLAKE3",
                    "count": len(records),
                    "merkle_root": b_root.hex(),
                    "tree_height": len(b_tree) - 1,
                    "salt_bytes": SALT_BYTES,
                    "computed_at_unix": sealed_ts
                }

                ing_payload = {
                    "df": df,
                    "records": records,
                    "csv_cols": csv_cols,
                    "sql_cols": sql_cols,
                    "target_col": target_col,
                    "batch_size": valid_batch_size,
                    "central_conn": central_conn,
                    "central_anchor": central_anchor,
                    "sha_entry_hexes": sha_entry_hexes,
                    "sha_chain_hexes": sha_chain_hexes,
                    "k_leaves": k_leaves,
                    "k_tree": k_tree,
                    "k_root": k_root,
                    "k_meta": k_meta,
                    "b_leaves": b_leaves,
                    "b_tree": b_tree,
                    "b_root": b_root,
                    "b_meta": b_meta,
                    "timings": {"sha_ms": sha_ms, "k_ms": k_ms, "b_ms": b_ms}
                }
                ing_payload["exports"] = build_export_bundles(ing_payload)
                st.session_state["ingested"] = ing_payload
                st.session_state.pop("sealed", None)
                st.session_state.pop("t3_audit_result", None)
                st.session_state.pop("t3_input_box", None)
                st.success(f"Ingested **{len(records):,}** of **{total_rows:,}** records and computed all 3 cryptographic digests & Merkle roots! Target column: **`{target_col}`**")

    if "ingested" in st.session_state:
        ing = st.session_state["ingested"]
        t = ing["timings"]
        exports = ing["exports"]

        c1, c2, c3 = st.columns(3)
        c1.metric("Centralized SHA-256 DB Seal", f"{t['sha_ms']:.2f} ms")
        c2.metric("Keccak-256 Leaves + Tree", f"{t['k_ms']:.2f} ms")
        c3.metric("BLAKE3 Leaves
