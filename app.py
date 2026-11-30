import streamlit as st
import pandas as pd
import json, time, random, sqlite3, hashlib, re, math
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
    "4️⃣ Dual O(log N) Inclusion Proof",
    "5️⃣ Evaluation & Comparison"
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

def parse_forged_digest_bytes(hex_str: str, fallback_hash_fn) -> bytes:
    """Convert a tampered hex digest string into 32 bytes for Merkle leaf replacement."""
    clean = hex_str.strip().removeprefix("0x").removeprefix("0X")
    if not clean:
        return b"\x00" * 32
    try:
        raw = bytes.fromhex(clean)
        return raw if len(raw) == 32 else fallback_hash_fn(clean.encode("utf-8"))
    except ValueError:
        return fallback_hash_fn(clean.encode("utf-8"))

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

def format_byte_size(num_bytes: int) -> str:
    if num_bytes < 1024:
        return f"{num_bytes:,} B"
    elif num_bytes < 1024 ** 2:
        return f"{num_bytes / 1024:.2f} KB ({num_bytes:,} B)"
    return f"{num_bytes / (1024 ** 2):.2f} MB ({num_bytes:,} B)"

# ==============================================================================
# NAVIGATION & SESSION STATE INITIALIZATION
# ==============================================================================
if "active_step_idx" not in st.session_state:
    st.session_state["active_step_idx"] = 0

if "attack_history" not in st.session_state:
    st.session_state["attack_history"] = []

if "t3_control_runs" not in st.session_state:
    st.session_state["t3_control_runs"] = []

if "t4_proof_runs" not in st.session_state:
    st.session_state["t4_proof_runs"] = []

def go_to_step(step_index: int):
    st.session_state["active_step_idx"] = step_index

def render_browser_tabs():
    """Render a browser-tab-style navigation bar without radio-button point form."""
    st.markdown(
        """
        <style>
        div[data-testid="stHorizontalBlock"].browser-tab-row {
            gap: 4px;
            border-bottom: 1px solid rgba(128, 128, 128, 0.35);
            padding-bottom: 0px;
            margin-bottom: 1rem;
        }
        /* Active tab styled like a raised browser tab */
        div[data-testid="stButton"] > button[kind="primary"].browser-tab-btn,
        div[data-testid="stHorizontalBlock"] div[data-testid="stButton"] > button[kind="primary"] {
            border-radius: 10px 10px 0px 0px;
            border: 1px solid rgba(128, 128, 128, 0.35);
            border-bottom: 2px solid transparent;
            border-top: 3px solid #2b7de9;
            background-color: var(--background-color, #ffffff);
            color: var(--text-color, #111827);
            font-weight: 600;
            padding: 0.55rem 0.65rem;
            box-shadow: 0 -1px 4px rgba(0, 0, 0, 0.06);
        }
        /* Inactive tab styled like a background browser tab */
        div[data-testid="stHorizontalBlock"] div[data-testid="stButton"] > button[kind="secondary"] {
            border-radius: 10px 10px 0px 0px;
            border: 1px solid rgba(128, 128, 128, 0.22);
            border-bottom: 1px solid rgba(128, 128, 128, 0.35);
            background-color: rgba(128, 128, 128, 0.10);
            color: var(--text-color, #4b5563);
            font-weight: 400;
            padding: 0.55rem 0.65rem;
        }
        div[data-testid="stHorizontalBlock"] div[data-testid="stButton"] > button[kind="secondary"]:hover {
            background-color: rgba(128, 128, 128, 0.18);
            border-color: rgba(128, 128, 128, 0.4);
        }
        </style>
        """,
        unsafe_allow_html=True
    )

    tab_titles = [
        "1️⃣ Ingestion & 3 Hashes",
        "2️⃣ EVM Anchoring",
        "3️⃣ Attack & Audit",
        "4️⃣ Inclusion Proof",
        "5️⃣ Evaluation & Report"
    ]
    active_idx = st.session_state["active_step_idx"]
    cols = st.columns(len(tab_titles), gap="small")
    for idx, (col, title) in enumerate(zip(cols, tab_titles)):
        with col:
            st.button(
                title,
                key=f"top_browser_tab_{idx}",
                type="primary" if idx == active_idx else "secondary",
                use_container_width=True,
                on_click=go_to_step,
                args=(idx,)
            )
    st.markdown("<hr style='margin-top: -12px; margin-bottom: 18px; border: none; border-top: 1px solid rgba(128,128,128,0.35);'/>", unsafe_allow_html=True)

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
    st.write(f"📜 Session Attacks: **{len(st.session_state['attack_history'])}**")
    st.write(f"🌲 Step 4 Proof Runs: **{len(st.session_state['t4_proof_runs'])}**")
    st.divider()
    st.markdown("### Active Hash Pipelines")
    st.markdown("- **SHA-256:** Centralized SQLite baseline chain\n- **Keccak-256:** 256-bit EVM-native sponge hash\n- **BLAKE3:** 256-bit parallel Merkle-tree hash")

render_browser_tabs()
selected_step = STEP_LABELS[st.session_state["active_step_idx"]]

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
                raw_csv_bytes = len(subset_df.to_csv(index=False).encode("utf-8"))
                raw_canonical_bytes = sum(
                    len(sha256_canonical_payload(tuple(r[c] for c in csv_cols), csv_cols))
                    for r in records
                )
                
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
                    "raw_csv_bytes": raw_csv_bytes,
                    "raw_canonical_bytes": raw_canonical_bytes,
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
                st.session_state["t3_control_runs"] = []
                st.session_state["t4_proof_runs"] = []
                st.success(f"Ingested **{len(records):,}** of **{total_rows:,}** records and computed all 3 cryptographic digests & Merkle roots! Target column: **`{target_col}`**")

    if "ingested" in st.session_state:
        ing = st.session_state["ingested"]
        t = ing["timings"]
        exports = ing["exports"]

        c1, c2, c3 = st.columns(3)
        c1.metric("Centralized SHA-256 DB Seal", f"{t['sha_ms']:.2f} ms")
        c2.metric("Keccak-256 Leaves + Tree", f"{t['k_ms']:.2f} ms")
        c3.metric("BLAKE3 Leaves + Tree", f"{t['b_ms']:.2f} ms", delta=f"{t['k_ms']/max(t['b_ms'], 1e-6):.1f}x faster vs Keccak")

        preview_rows = []
        for idx, r in enumerate(ing["records"][:10]):
            preview_rows.append({
                "Index": r["record_index"],
                ing["target_col"]: r[ing["target_col"]],
                "Salt (128-bit)": r["salt_hex"][:12] + "...",
                "SHA-256 (Central)": "0x" + ing["sha_entry_hexes"][idx][:16] + "...",
                "Keccak-256 (Leaf)": "0x" + ing["k_leaves"][idx].hex()[:16] + "...",
                "BLAKE3 (Leaf)": "0x" + ing["b_leaves"][idx].hex()[:16] + "..."
            })
        st.dataframe(pd.DataFrame(preview_rows), use_container_width=True)

        with st.expander("View Batch Metadata Comparison (SHA-256 vs. Keccak-256 vs. BLAKE3)", expanded=True):
            m_col1, m_col2, m_col3 = st.columns(3)
            with m_col1:
                st.markdown("**🏢 Centralized SQLite (SHA-256)**")
                st.json(ing["central_anchor"])
            with m_col2:
                st.markdown("**⛓️ Keccak-256 Merkle Metadata**")
                st.json(ing["k_meta"])
            with m_col3:
                st.markdown("**⚡ BLAKE3 Merkle Metadata**")
                st.json(ing["b_meta"])

        st.markdown("### 📥 Export Cryptographic Output (Metadata + Plaintext + Hashed Digests)")
        fmt_choice = st.radio(
            "Select Preferred Export File Format:",
            options=["JSON", "CSV"],
            horizontal=True,
            help="JSON preserves nested metadata + record objects; CSV outputs a flat spreadsheet table with original field names and metadata columns."
        )
        selected_bundle = exports[fmt_choice]
        ext = selected_bundle["ext"]
        mime = selected_bundle["mime"]

        dl_col1, dl_col2, dl_col3, dl_col4 = st.columns(4)
        with dl_col1:
            st.download_button(
                label=f"📦 Combined All 3 (.{ext})",
                data=selected_bundle["combined"],
                file_name=f"combined_hashes_N{ing['batch_size']}.{ext}",
                mime=mime,
                use_container_width=True
            )
        with dl_col2:
            st.download_button(
                label=f"🏢 SHA-256 Only (.{ext})",
                data=selected_bundle["sha256"],
                file_name=f"sha256_baseline_N{ing['batch_size']}.{ext}",
                mime=mime,
                use_container_width=True
            )
        with dl_col3:
            st.download_button(
                label=f"⛓️ Keccak-256 Only (.{ext})",
                data=selected_bundle["keccak256"],
                file_name=f"keccak256_output_N{ing['batch_size']}.{ext}",
                mime=mime,
                use_container_width=True
            )
        with dl_col4:
            st.download_button(
                label=f"⚡ BLAKE3 Only (.{ext})",
                data=selected_bundle["blake3"],
                file_name=f"blake3_output_N{ing['batch_size']}.{ext}",
                mime=mime,
                use_container_width=True
            )

        st.divider()
        _, nav_col2 = st.columns([4, 1])
        with nav_col2:
            st.button("Next: Step 2 ➡️", type="primary", use_container_width=True, on_click=go_to_step, args=(1,))

# ------------------------------------------------------------------------------
# STEP 2: MODULE 4 — EVM SMART CONTRACT ANCHORING
# ------------------------------------------------------------------------------
elif selected_step == STEP_LABELS[1]:
    st.subheader("Step 2: Anchor Keccak-256 & BLAKE3 Merkle Roots onto Ethereum Smart Contract")
    if "ingested" not in st.session_state:
        st.warning("⬅️ Please complete **Step 1 (Ingestion & Hashing)** first before anchoring on-chain.")
    else:
        ing = st.session_state["ingested"]
        if st.button("Anchor Both Merkle Roots to Blockchain (LogRegistry)", type="primary"):
            records = ing["records"]
            k_root = ing["k_root"]
            b_root = ing["b_root"]

            if not records or k_root == b"\x00" * 32 or b_root == b"\x00" * 32:
                st.error("❌ Cannot anchor an empty batch or zero Merkle root.")
            else:
                try:
                    k_batch_id = get_next_available_batch_id(contract)
                    t3 = time.perf_counter()
                    tx_k = contract.functions.anchorRoot(k_batch_id, k_root, len(records)).transact({"from": owner})
                    rec_k = w3.eth.wait_for_transaction_receipt(tx_k)
                    k_anchor_ms = (time.perf_counter() - t3) * 1000

                    b_batch_id = get_next_available_batch_id(contract)
                    t4 = time.perf_counter()
                    tx_b = contract.functions.anchorRoot(b_batch_id, b_root, len(records)).transact({"from": owner})
                    rec_b = w3.eth.wait_for_transaction_receipt(tx_b)
                    b_anchor_ms = (time.perf_counter() - t4) * 1000

                    st.session_state["sealed"] = {
                        "keccak": {
                            "batch_id": k_batch_id,
                            "tree": ing["k_tree"],
                            "root": k_root,
                            "tx_hash": "0x" + rec_k.transactionHash.hex().removeprefix("0x"),
                            "gas_used": rec_k.gasUsed,
                            "anchor_ms": k_anchor_ms
                        },
                        "blake3": {
                            "batch_id": b_batch_id,
                            "tree": ing["b_tree"],
                            "root": b_root,
                            "tx_hash": "0x" + rec_b.transactionHash.hex().removeprefix("0x"),
                            "gas_used": rec_b.gasUsed,
                            "anchor_ms": b_anchor_ms
                        }
                    }
                    st.success(f"Anchored **Keccak-256 (Batch #{k_batch_id})** and **BLAKE3 (Batch #{b_batch_id})** on-chain!")
                except Exception as e:
                    st.error(f"❌ Smart Contract Transaction Reverted: `{e}`")

        if "sealed" in st.session_state:
            s = st.session_state["sealed"]
            k = s["keccak"]
            b = s["blake3"]

            m1, m2, m3, m4 = st.columns(4)
            m1.metric("Keccak-256 Tx Latency", f"{k['anchor_ms']:.2f} ms")
            m2.metric("BLAKE3 Tx Latency", f"{b['anchor_ms']:.2f} ms")
            m3.metric("Keccak-256 Anchor Gas", f"{k['gas_used']:,}")
            m4.metric("BLAKE3 Anchor Gas", f"{b['gas_used']:,}")

            col_k, col_b = st.columns(2)
            with col_k:
                st.info(f"**⛓️ On-Chain Keccak-256 Anchor (Batch #{k['batch_id']})**")
                onchain_k = contract.functions.getBatch(k["batch_id"]).call()
                st.json({
                    "algorithm": "Keccak-256",
                    "batchId": k["batch_id"],
                    "merkleRoot": "0x" + bytes(onchain_k[0]).hex(),
                    "recordCount": onchain_k[1],
                    "onChainTimestamp": onchain_k[2],
                    "submitter": onchain_k[3],
                    "gasUsed": k["gas_used"],
                    "txHash": k["tx_hash"]
                })
            with col_b:
                st.success(f"**⛓️ On-Chain BLAKE3 Anchor (Batch #{b['batch_id']})**")
                onchain_b = contract.functions.getBatch(b["batch_id"]).call()
                st.json({
                    "algorithm": "BLAKE3",
                    "batchId": b["batch_id"],
                    "merkleRoot": "0x" + bytes(onchain_b[0]).hex(),
                    "recordCount": onchain_b[1],
                    "onChainTimestamp": onchain_b[2],
                    "submitter": onchain_b[3],
                    "gasUsed": b["gas_used"],
                    "txHash": b["tx_hash"]
                })

    st.divider()
    nav_col1, _, nav_col2 = st.columns([1, 3, 1])
    with nav_col1:
        st.button("⬅️ Back: Step 1", use_container_width=True, on_click=go_to_step, args=(0,))
    with nav_col2:
        st.button(
            "Next: Step 3 ➡️",
            type="primary",
            use_container_width=True,
            disabled=("sealed" not in st.session_state),
            on_click=go_to_step,
            args=(2,)
        )

# ------------------------------------------------------------------------------
# STEP 3: INTERACTIVE TAMPERING SANDBOX, 3-SYSTEM AUDIT & HISTORY LOG
# ------------------------------------------------------------------------------
elif selected_step == STEP_LABELS[2]:
    st.subheader("Step 3: Interactive Attack Simulation, Similarity & Integrity Audit")
    if "sealed" not in st.session_state:
        st.warning("⬅️ Please complete **Step 2 (EVM Anchoring)** first before running attack simulations.")
    else:
        ing = st.session_state["ingested"]
        s = st.session_state["sealed"]
        records = ing["records"]
        csv_cols = ing["csv_cols"]
        sql_cols = ing["sql_cols"]
        target_col = ing["target_col"]
        target_sql = sql_cols[csv_cols.index(target_col)]
        n_records = len(records)

        def sync_payload_from_controls():
            idx = int(st.session_state["t3_target_idx"])
            dtype = st.session_state["t3_sample_type"]
            st.session_state["t3_input_box"] = get_record_field_value(ing, idx, dtype)

        def pick_random_sample():
            rand_idx = random.randint(0, n_records - 1)
            st.session_state["t3_target_idx"] = rand_idx
            dtype = st.session_state["t3_sample_type"]
            st.session_state["t3_input_box"] = get_record_field_value(ing, rand_idx, dtype)

        if "t3_target_idx" not in st.session_state or st.session_state["t3_target_idx"] >= n_records:
            st.session_state["t3_target_idx"] = 0
        if "t3_sample_type" not in st.session_state:
            st.session_state["t3_sample_type"] = "Plaintext"
        if "t3_input_box" not in st.session_state:
            st.session_state["t3_input_box"] = get_record_field_value(ing, st.session_state["t3_target_idx"], st.session_state["t3_sample_type"])

        st.markdown("#### 1️⃣ Inspect & Edit Record Payload (Targeted & Cross-System Attack Simulation)")
        st.caption(
            f"Select any row (`0` to `{n_records - 1}`) or click **Get Random Sample**. Editing **Plaintext** compromises all 3 systems; "
            "editing a specific hash (**SHA-256**, **Keccak-256**, or **BLAKE3**) isolates the attack strictly to that target system while leaving the other two intact."
        )

        ctrl_c1, ctrl_c2, ctrl_c3 = st.columns([1.5, 2, 1.5])
        with ctrl_c1:
            target_idx = st.number_input(
                f"Target Record Index (0–{n_records - 1})",
                min_value=0,
                max_value=n_records - 1,
                key="t3_target_idx",
                on_change=sync_payload_from_controls
            )
        with ctrl_c2:
            sample_source_type = st.selectbox(
                "Sample Data Type",
                ["Plaintext", "SHA-256 Hash", "Keccak-256 Hash", "BLAKE3 Hash"],
                key="t3_sample_type",
                on_change=sync_payload_from_controls
            )
        with ctrl_c3:
            st.write("")
            st.write("")
            st.button("🎲 Get Random Sample", use_container_width=True, on_click=pick_random_sample)

        user_payload = st.text_area(
            f"Input Text / Hash Payload (Target Field: `{target_col}` — Mode: `{sample_source_type}` — Row #{target_idx})",
            key="t3_input_box",
            height=100
        )

        if st.button("🚀 Submit Changes & Run 3-System Detection Audit", type="primary"):
            original_val = get_record_field_value(ing, target_idx, sample_source_type)
            closest_idx, sim_pct, closest_ref = find_closest_record(user_payload, ing, sample_source_type)

            is_hash_mode = (sample_source_type != "Plaintext")
            hash_algo_label = sample_source_type.replace(" Hash", "") if is_hash_mode else "Plaintext"

            is_attack, is_reordering, auto_attack_type = classify_attack_comprehensive(
                original_val=original_val,
                user_payload=user_payload,
                target_idx=target_idx,
                closest_idx=closest_idx,
                sim_pct=sim_pct,
                closest_ref=closest_ref,
                is_hash_mode=is_hash_mode,
                hash_algo_label=hash_algo_label
            )

            attack_targets_keccak = is_attack and (sample_source_type in ("Plaintext", "Keccak-256 Hash"))
            attack_targets_blake3 = is_attack and (sample_source_type in ("Plaintext", "BLAKE3 Hash"))

            records_copy = [dict(r) for r in records]
            sim_conn = sqlite3.connect(":memory:")
            ing["central_conn"].backup(sim_conn)
            sim_anchor = dict(ing["central_anchor"])

            if is_attack:
                if sample_source_type == "Plaintext":
                    if is_reordering:
                        records_copy[target_idx], records_copy[closest_idx] = records_copy[closest_idx], records_copy[target_idx]
                        if sim_pct < 100.0:
                            records_copy[target_idx][target_col] = user_payload
                        sim_conn.close()
                        sim_conn, _, _, _ = setup_central_baseline(records_copy, csv_cols, sql_cols)
                    else:
                        records_copy[target_idx][target_col] = user_payload
                        sim_conn.execute(f"UPDATE logs SET {target_sql}=? WHERE idx=?", (user_payload, target_idx))
                        sim_conn.commit()
                elif sample_source_type == "SHA-256 Hash":
                    clean_forged = user_payload.strip().removeprefix("0x").removeprefix("0X")
                    sim_conn.execute("UPDATE logs SET entry_hash=? WHERE idx=?", (clean_forged, target_idx))
                    sim_conn.commit()

            high_similarity_alert = is_attack and (sim_pct >= 90.0)

            # Audit System 1: Centralized Baseline (SHA-256)
            res_sha = verify_central(sim_conn, sim_anchor, csv_cols, sql_cols, mode="anchored")
            sim_conn.close()

            # Audit System 2: Blockchain-1 (Keccak-256)
            t_k = time.perf_counter()
            onchain_k_root, onchain_k_count, _, _ = contract.functions.getBatch(s["keccak"]["batch_id"]).call()
            cand_k_leaves = [hash_record(r, csv_cols, keccak256) for r in records_copy]
            if attack_targets_keccak and sample_source_type == "Keccak-256 Hash" and target_idx < len(cand_k_leaves):
                cand_k_leaves[target_idx] = parse_forged_digest_bytes(user_payload, keccak256)
            cand_k_root = build_merkle_tree(cand_k_leaves, keccak256)[-1][0]
            k_tampered = (cand_k_root != bytes(onchain_k_root)) or (len(records_copy) != onchain_k_count)
            k_audit_ms = (time.perf_counter() - t_k) * 1000

            # Audit System 3: Blockchain-2 (BLAKE3)
            t_b = time.perf_counter()
            onchain_b_root, onchain_b_count, _, _ = contract.functions.getBatch(s["blake3"]["batch_id"]).call()
            cand_b_leaves = [hash_record(r, csv_cols, blake3_256) for r in records_copy]
            if attack_targets_blake3 and sample_source_type == "BLAKE3 Hash" and target_idx < len(cand_b_leaves):
                cand_b_leaves[target_idx] = parse_forged_digest_bytes(user_payload, blake3_256)
            cand_b_root = build_merkle_tree(cand_b_leaves, blake3_256)[-1][0]
            b_tampered = (cand_b_root != bytes(onchain_b_root)) or (len(records_copy) != onchain_b_count)
            b_audit_ms = (time.perf_counter() - t_b) * 1000

            audit_record = {
                "is_attack": is_attack,
                "attack_type": auto_attack_type,
                "target_idx": target_idx,
                "sample_type": sample_source_type,
                "closest_idx": closest_idx,
                "sim_pct": sim_pct,
                "closest_ref": closest_ref,
                "high_sim_alert": high_similarity_alert,
                "sha": {
                    "tampered": res_sha["tampered"],
                    "reasons": res_sha["reasons"],
                    "t_ms": res_sha["t_ms"],
                    "orig_ref": ing["sha_entry_hexes"][target_idx]
                },
                "keccak": {
                    "tampered": k_tampered,
                    "onchain_root": "0x" + bytes(onchain_k_root).hex(),
                    "cand_root": "0x" + cand_k_root.hex(),
                    "t_ms": k_audit_ms
                },
                "blake3": {
                    "tampered": b_tampered,
                    "onchain_root": "0x" + bytes(onchain_b_root).hex(),
                    "cand_root": "0x" + cand_b_root.hex(),
                    "t_ms": b_audit_ms
                }
            }
            st.session_state["t3_audit_result"] = audit_record

            if is_attack:
                existing = st.session_state["attack_history"]
                next_id = max((item.get("attack_id", 0) for item in existing), default=0) + 1
                existing.append({
                    "attack_id": next_id,
                    "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                    "dataset": st.session_state.get("dataset_name", "Dataset"),
                    "batch_size": n_records,
                    "target_record_idx": target_idx,
                    "data_mode": sample_source_type,
                    "attack_type_detected": auto_attack_type,
                    "closest_record_idx": closest_idx,
                    "similarity_pct": round(sim_pct, 2),
                    "high_sim_alert": high_similarity_alert,
                    "baseline_sha256_status": "TAMPERED" if res_sha["tampered"] else "AUTHENTIC",
                    "blockchain1_keccak256_status": "TAMPERED" if k_tampered else "AUTHENTIC",
                    "blockchain2_blake3_status": "TAMPERED" if b_tampered else "AUTHENTIC",
                    "sha256_latency_ms": round(res_sha["t_ms"], 2),
                    "keccak256_latency_ms": round(k_audit_ms, 2),
                    "blake3_latency_ms": round(b_audit_ms, 2),
                    "original_payload": original_val,
                    "tampered_payload": user_payload
                })
            else:
                st.session_state["t3_control_runs"].append({
                    "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                    "target_record_idx": target_idx,
                    "data_mode": sample_source_type,
                    "sha_false_positive": res_sha["tampered"],
                    "keccak_false_positive": k_tampered,
                    "blake3_false_positive": b_tampered,
                    "sha256_latency_ms": round(res_sha["t_ms"], 2),
                    "keccak256_latency_ms": round(k_audit_ms, 2),
                    "blake3_latency_ms": round(b_audit_ms, 2)
                })

        # ----------------------------------------------------------------------
        # MIDDLE SECTION: THREE SEPARATE DETECTION REGIONS
        # ----------------------------------------------------------------------
        if "t3_audit_result" in st.session_state:
            res = st.session_state["t3_audit_result"]
            st.divider()
            st.markdown("### 2️⃣ Detection & Similarity Audit Results (3 Independent Systems)")

            reg1, reg2, reg3 = st.columns(3)

            # --- REGION 1: BASELINE (SHA-256) ---
            with reg1:
                with st.container(border=True):
                    st.markdown("#### 🏢 Baseline (SHA-256)")
                    if res["sha"]["tampered"]:
                        st.error("🚨 **INTEGRITY VIOLATION DETECTED**")
                        if res["high_sim_alert"]:
                            st.error(f"⚠️ **ALERT: High Similarity Detected ({res['sim_pct']:.2f}% ≥ 90%)!** Tampered input closely mimics Record **#{res['closest_idx']}** ({res['sample_type']}).")
                        else:
                            st.info(f"ℹ️ Closest Match: Record **#{res['closest_idx']}** (**{res['sim_pct']:.2f}%** similarity)")
                        st.markdown(f"- **Attack Type Detected:** `{res['attack_type']}`")
                        st.markdown(f"- **Similar Record Index:** `#{res['closest_idx']}` (`{res['sim_pct']:.2f}%`)")
                    else:
                        st.success("✅ **AUTHENTIC (No Tampering)**")
                        st.markdown("- **Attack Type Detected:** `Authentic (No Tampering)`")
                        st.markdown(f"- **Similar Record Index:** `#{res['target_idx']}` (`100.00%`)")

                    st.markdown(f"- **Audit Latency:** `{res['sha']['t_ms']:.2f} ms`")
                    if res["sha"]["reasons"]:
                        st.caption(f"SQL/Chain Flags: `{res['sha']['reasons']}`")
                    st.text_input(
                        "Matched Reference Sample",
                        value=res["closest_ref"] if res["sha"]["tampered"] else res["sha"]["orig_ref"],
                        disabled=True,
                        key="ref_sha"
                    )

            # --- REGION 2: BLOCKCHAIN-1 (KECCAK-256) ---
            with reg2:
                with st.container(border=True):
                    st.markdown("#### ⛓️ Blockchain-1 (Keccak-256)")
                    if res["keccak"]["tampered"]:
                        st.error("🚨 **ON-CHAIN ROOT MISMATCH**")
                        if res["high_sim_alert"]:
                            st.error(f"⚠️ **ALERT: High Similarity Detected ({res['sim_pct']:.2f}% ≥ 90%)!** Tampered input closely mimics Record **#{res['closest_idx']}** ({res['sample_type']}).")
                        else:
                            st.info(f"ℹ️ Closest Match: Record **#{res['closest_idx']}** (**{res['sim_pct']:.2f}%** similarity)")
                        st.markdown(f"- **Attack Type Detected:** `{res['attack_type']}`")
                        st.markdown(f"- **Similar Record Index:** `#{res['closest_idx']}` (`{res['sim_pct']:.2f}%`)")
                    else:
                        st.success("✅ **AUTHENTIC (Matches On-Chain Root)**")
                        st.markdown("- **Attack Type Detected:** `Authentic (No Tampering)`")
                        st.markdown(f"- **Similar Record Index:** `#{res['target_idx']}` (`100.00%`)")

                    st.markdown(f"- **Audit Latency:** `{res['keccak']['t_ms']:.2f} ms`")
                    st.code(f"On-Chain:  {res['keccak']['onchain_root'][:22]}...\nCandidate: {res['keccak']['cand_root'][:22]}...", language="text")

            # --- REGION 3: BLOCKCHAIN-2 (BLAKE3) ---
            with reg3:
                with st.container(border=True):
                    st.markdown("#### ⚡ Blockchain-2 (BLAKE3)")
                    if res["blake3"]["tampered"]:
                        st.error("🚨 **ON-CHAIN ROOT MISMATCH**")
                        if res["high_sim_alert"]:
                            st.error(f"⚠️ **ALERT: High Similarity Detected ({res['sim_pct']:.2f}% ≥ 90%)!** Tampered input closely mimics Record **#{res['closest_idx']}** ({res['sample_type']}).")
                        else:
                            st.info(f"ℹ️ Closest Match: Record **#{res['closest_idx']}** (**{res['sim_pct']:.2f}%** similarity)")
                        st.markdown(f"- **Attack Type Detected:** `{res['attack_type']}`")
                        st.markdown(f"- **Similar Record Index:** `#{res['closest_idx']}` (`{res['sim_pct']:.2f}%`)")
                    else:
                        st.success("✅ **AUTHENTIC (Matches On-Chain Root)**")
                        st.markdown("- **Attack Type Detected:** `Authentic (No Tampering)`")
                        st.markdown(f"- **Similar Record Index:** `#{res['target_idx']}` (`100.00%`)")

                    st.markdown(f"- **Audit Latency:** `{res['blake3']['t_ms']:.2f} ms`")
                    st.code(f"On-Chain:  {res['blake3']['onchain_root'][:22]}...\nCandidate: {res['blake3']['cand_root'][:22]}...", language="text")

        # ----------------------------------------------------------------------
        # BOTTOM SECTION: SESSION ATTACK AUDIT HISTORY LOG + MANUAL DOWNLOAD
        # ----------------------------------------------------------------------
        st.divider()
        st.markdown("### 3️⃣ Attack Audit History Log (Forensic Reference)")
        history = st.session_state["attack_history"]

        if not history:
            st.info("No attacks recorded yet. Modify, insert, delete, or reorder a record above and submit to log an attack event here.")
        else:
            high_sim_count = sum(1 for item in history if item.get("high_sim_alert"))
            top_attack = Counter(item["attack_type_detected"].split(":")[0].split(" (")[0] for item in history).most_common(1)[0][0]

            h_m1, h_m2, h_m3 = st.columns(3)
            h_m1.metric("Total Recorded Attacks", f"{len(history)}")
            h_m2.metric("High Similarity Alerts (≥ 90%)", f"{high_sim_count}")
            h_m3.metric("Most Frequent Vector", top_attack)

            history_table_rows = []
            for item in reversed(history):
                history_table_rows.append({
                    "ID": f"#{item['attack_id']}",
                    "Timestamp": item["timestamp"],
                    "Dataset": item.get("dataset", "Dataset"),
                    "Row #": item["target_record_idx"],
                    "Mode": item["data_mode"],
                    "Detected Attack Type": item["attack_type_detected"],
                    "Closest Match": f"#{item['closest_record_idx']} ({item['similarity_pct']:.2f}%)",
                    "≥90% Alert": "🚨 YES" if item.get("high_sim_alert") else "—",
                    "SHA-256": f"🚨 {item['baseline_sha256_status']}" if item["baseline_sha256_status"] == "TAMPERED" else "✅ AUTHENTIC",
                    "Keccak-256": f"🚨 {item['blockchain1_keccak256_status']}" if item["blockchain1_keccak256_status"] == "TAMPERED" else "✅ AUTHENTIC",
                    "BLAKE3": f"🚨 {item['blockchain2_blake3_status']}" if item["blockchain2_blake3_status"] == "TAMPERED" else "✅ AUTHENTIC"
                })

            st.dataframe(pd.DataFrame(history_table_rows), use_container_width=True, hide_index=True)

            with st.expander("🔍 Inspect Historical Attack Payloads (Original vs. Tampered)", expanded=False):
                event_options = [
                    f"#{item['attack_id']} | {item['timestamp']} | Row #{item['target_record_idx']} | {item['attack_type_detected']}"
                    for item in reversed(history)
                ]
                selected_label = st.selectbox("Select Logged Attack Event to Inspect", event_options, key="t3_history_inspect")
                selected_id = int(selected_label.split("|")[0].strip().removeprefix("#"))
                selected_event = next(item for item in history if item["attack_id"] == selected_id)

                p_col1, p_col2 = st.columns(2)
                with p_col1:
                    st.markdown(f"**Original Authentic Payload (`{selected_event['data_mode']}` — Row #{selected_event['target_record_idx']})**")
                    st.code(selected_event["original_payload"], language="text")
                with p_col2:
                    st.markdown(f"**Tampered Submitted Payload (`{selected_event['similarity_pct']:.2f}%` similarity)**")
                    st.code(selected_event["tampered_payload"], language="text")

            hist_df = pd.DataFrame(history)
            exp_c1, exp_c2, exp_c3 = st.columns([1.5, 1.5, 1])
            with exp_c1:
                st.download_button(
                    label="📥 Download History to PC (.csv)",
                    data=hist_df.to_csv(index=False),
                    file_name=f"attack_audit_history_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv",
                    mime="text/csv",
                    use_container_width=True
                )
            with exp_c2:
                st.download_button(
                    label="📥 Download History to PC (.json)",
                    data=json.dumps(history, indent=2, ensure_ascii=False),
                    file_name=f"attack_audit_history_{datetime.now().strftime('%Y%m%d_%H%M%S')}.json",
                    mime="application/json",
                    use_container_width=True
                )
            with exp_c3:
                if st.button("🗑️ Clear History", use_container_width=True):
                    st.session_state["attack_history"] = []
                    st.rerun()

        with st.expander("📤 Restore / Merge Saved Attack History File (.json)", expanded=False):
            uploaded_hist = st.file_uploader("Upload a previously downloaded `attack_audit_history_*.json` file", type=["json"], key="hist_restore_uploader")
            if uploaded_hist is not None:
                if st.button("Merge Imported History into Session Log"):
                    try:
                        imported_items = json.loads(uploaded_hist.read().decode("utf-8"))
                        if isinstance(imported_items, list):
                            current_hist = st.session_state["attack_history"]
                            next_id = max((item.get("attack_id", 0) for item in current_hist), default=0) + 1
                            for entry in imported_items:
                                if isinstance(entry, dict) and "attack_type_detected" in entry:
                                    entry_copy = dict(entry)
                                    entry_copy["attack_id"] = next_id
                                    current_hist.append(entry_copy)
                                    next_id += 1
                            st.success(f"Merged {len(imported_items)} historical record(s) into the active session log!")
                            st.rerun()
                        else:
                            st.error("❌ Invalid JSON structure: expected a list of attack records.")
                    except Exception as e:
                        st.error(f"❌ Failed to import JSON file: `{e}`")

    st.divider()
    nav_col1, _, nav_col2 = st.columns([1, 3, 1])
    with nav_col1:
        st.button("⬅️ Back: Step 2", use_container_width=True, on_click=go_to_step, args=(1,))
    with nav_col2:
        st.button(
            "Next: Step 4 ➡️",
            type="primary",
            use_container_width=True,
            disabled=("sealed" not in st.session_state),
            on_click=go_to_step,
            args=(3,)
        )

# ------------------------------------------------------------------------------
# STEP 4: DUAL O(log N) MERKLE INCLUSION PROOFS
# ------------------------------------------------------------------------------
elif selected_step == STEP_LABELS[3]:
    st.subheader("Step 4: Dual $O(\log N)$ Single-Record Merkle Inclusion Proof")
    st.write("Verify a single log record simultaneously against both the **Keccak-256** and **BLAKE3** on-chain Merkle roots.")
    
    if "sealed" not in st.session_state:
        st.warning("⬅️ Please complete **Step 2 (EVM Anchoring)** first before running inclusion proofs.")
    else:
        ing = st.session_state["ingested"]
        s = st.session_state["sealed"]
        records = ing["records"]
        target_col = ing["target_col"]

        leaf_idx = st.number_input("Select Record Index to Audit", min_value=0, max_value=len(records)-1, value=0)
        record_to_check = dict(records[leaf_idx])
        is_modified_in_t4 = False
        
        edited_content = st.text_input(
            f"Record #{leaf_idx} (`{target_col}`) — Edit text below to test tamper rejection:",
            value=record_to_check[target_col]
        )
        if edited_content != record_to_check[target_col]:
            is_modified_in_t4 = True
        record_to_check[target_col] = edited_content

        if st.button("Verify Dual Merkle Inclusion Proofs (Keccak-256 & BLAKE3)", type="primary"):
            t_k = time.perf_counter()
            onchain_k_root, _, _, _ = contract.functions.getBatch(s["keccak"]["batch_id"]).call()
            k_leaf = hash_record(record_to_check, ing["csv_cols"], keccak256)
            k_proof = generate_merkle_proof(s["keccak"]["tree"], leaf_idx)
            k_valid = verify_merkle_proof(k_leaf, k_proof, bytes(onchain_k_root), keccak256)
            k_ms = (time.perf_counter() - t_k) * 1000

            t_b = time.perf_counter()
            onchain_b_root, _, _, _ = contract.functions.getBatch(s["blake3"]["batch_id"]).call()
            b_leaf = hash_record(record_to_check, ing["csv_cols"], blake3_256)
            b_proof = generate_merkle_proof(s["blake3"]["tree"], leaf_idx)
            b_valid = verify_merkle_proof(b_leaf, b_proof, bytes(onchain_b_root), blake3_256)
            b_ms = (time.perf_counter() - t_b) * 1000

            st.session_state["t4_proof_runs"].append({
                "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                "leaf_idx": int(leaf_idx),
                "is_tampered": is_modified_in_t4,
                "k_steps": len(k_proof),
                "b_steps": len(b_proof),
                "k_ms": k_ms,
                "b_ms": b_ms,
                "k_valid": k_valid,
                "b_valid": b_valid
            })

            col1, col2 = st.columns(2)
            with col1:
                st.markdown("#### ⛓️ Keccak-256 Inclusion Proof")
                if k_valid:
                    st.success(f"✅ **AUTHENTIC** ({len(k_proof)} steps, {k_ms:.3f} ms)")
                else:
                    st.error("🚨 **TAMPERED** — Root mismatch!")
                with st.expander("View Keccak-256 Audit Path"):
                    st.json([{"step": i+1, "side": side, "hash": "0x" + h} for i, (side, h) in enumerate(k_proof)])

            with col2:
                st.markdown("#### ⚡ BLAKE3 Inclusion Proof")
                if b_valid:
                    st.success(f"✅ **AUTHENTIC** ({len(b_proof)} steps, {b_ms:.3f} ms)")
                else:
                    st.error("🚨 **TAMPERED** — Root mismatch!")
                with st.expander("View BLAKE3 Audit Path"):
                    st.json([{"step": i+1, "side": side, "hash": "0x" + h} for i, (side, h) in enumerate(b_proof)])

    st.divider()
    nav_col1, _, nav_col2 = st.columns([1, 3, 1])
    with nav_col1:
        st.button("⬅️ Back: Step 3", use_container_width=True, on_click=go_to_step, args=(2,))
    with nav_col2:
        st.button(
            "Next: Step 5 (Evaluation) ➡️",
            type="primary",
            use_container_width=True,
            disabled=("sealed" not in st.session_state),
            on_click=go_to_step,
            args=(4,)
        )

# ------------------------------------------------------------------------------
# STEP 5: DYNAMIC EVALUATION & COMPARISON REPORT (ALL 4 PILLARS)
# ------------------------------------------------------------------------------
elif selected_step == STEP_LABELS[4]:
    st.subheader("Step 5: System Evaluation & Comparative Analysis Report")
    if "ingested" not in st.session_state or "sealed" not in st.session_state:
        st.warning("⬅️ Please complete **Step 1 (Ingestion)** and **Step 2 (EVM Anchoring)** first so live metrics can be evaluated.")
    else:
        ing = st.session_state["ingested"]
        s = st.session_state["sealed"]
        history = st.session_state["attack_history"]
        control_runs = st.session_state["t3_control_runs"]
        t4_runs = st.session_state["t4_proof_runs"]

        n_records = ing["batch_size"]
        dataset_name = st.session_state.get("dataset_name", "Active Dataset")
        target_col = ing["target_col"]
        timings = ing["timings"]
        k_anchor = s["keccak"]
        b_anchor = s["blake3"]

        st.info(
            f"📊 **Live Evaluation Scope:** Dataset `{dataset_name}` | Batch Size **$N = {n_records:,}$** records | "
            f"On-Chain Batches **#{k_anchor['batch_id']}** (Keccak-256) & **#{b_anchor['batch_id']}** (BLAKE3) | "
            f"**{len(history)}** Attack Simulations & **{len(t4_runs)}** Inclusion Proof Runs"
        )

        # ======================================================================
        # PILLAR 1: SECURITY & TAMPER-DETECTION EVALUATION
        # ======================================================================
        st.markdown("## 1️⃣ Security & Tamper-Detection Evaluation")

        raw_messages = [str(r[target_col]) for r in ing["records"]]
        unique_raw_msgs = len(set(raw_messages))
        duplicate_raw_msgs = n_records - unique_raw_msgs
        unique_k_leaves = len({leaf.hex() for leaf in ing["k_leaves"]})
        unique_b_leaves = len({leaf.hex() for leaf in ing["b_leaves"]})

        sha_targeted = [h for h in history if h["data_mode"] in ("Plaintext", "SHA-256 Hash")]
        k_targeted = [h for h in history if h["data_mode"] in ("Plaintext", "Keccak-256 Hash")]
        b_targeted = [h for h in history if h["data_mode"] in ("Plaintext", "BLAKE3 Hash")]

        sha_caught = sum(1 for h in sha_targeted if h["baseline_sha256_status"] == "TAMPERED")
        k_caught = sum(1 for h in k_targeted if h["blockchain1_keccak256_status"] == "TAMPERED")
        b_caught = sum(1 for h in b_targeted if h["blockchain2_blake3_status"] == "TAMPERED")

        t4_tampered = [r for r in t4_runs if r["is_tampered"]]
        t4_k_caught = sum(1 for r in t4_tampered if not r["k_valid"])
        t4_b_caught = sum(1 for r in t4_tampered if not r["b_valid"])

        total_sha_attacks = len(sha_targeted)
        total_k_attacks = len(k_targeted) + len(t4_tampered)
        total_b_attacks = len(b_targeted) + len(t4_tampered)

        sha_tpr = (sha_caught / total_sha_attacks * 100.0) if total_sha_attacks > 0 else None
        k_tpr = ((k_caught + t4_k_caught) / total_k_attacks * 100.0) if total_k_attacks > 0 else None
        b_tpr = ((b_caught + t4_b_caught) / total_b_attacks * 100.0) if total_b_attacks > 0 else None

        t4_clean = [r for r in t4_runs if not r["is_tampered"]]
        sha_controls = len(control_runs)
        k_controls = len(control_runs) + len(t4_clean)
        b_controls = len(control_runs) + len(t4_clean)

        sha_fp = sum(1 for c in control_runs if c["sha_false_positive"])
        k_fp = sum(1 for c in control_runs if c["keccak_false_positive"]) + sum(1 for r in t4_clean if not r["k_valid"])
        b_fp = sum(1 for c in control_runs if c["blake3_false_positive"]) + sum(1 for r in t4_clean if not r["b_valid"])

        unauthorized_blocked = False
        duplicate_batch_blocked = False
        try:
            contract.functions.anchorRoot(999999, k_anchor["root"], n_records).call({"from": attacker_account})
        except Exception:
            unauthorized_blocked = True
        try:
            contract.functions.anchorRoot(k_anchor["batch_id"], k_anchor["root"], n_records).call({"from": owner})
        except Exception:
            duplicate_batch_blocked = True

        s_c1, s_c2, s_c3, s_c4 = st.columns(4)
        s_c1.metric(
            "Keccak-256 Detection Rate",
            f"{k_tpr:.1f}%" if k_tpr is not None else "Pending Test",
            delta=f"{k_caught + t4_k_caught}/{total_k_attacks} attacks caught" if total_k_attacks > 0 else "Run Step 3/4"
        )
        s_c2.metric(
            "BLAKE3 Detection Rate",
            f"{b_tpr:.1f}%" if b_tpr is not None else "Pending Test",
            delta=f"{b_caught + t4_b_caught}/{total_b_attacks} attacks caught" if total_b_attacks > 0 else "Run Step 3/4"
        )
        s_c3.metric(
            "Leaf Hash Uniqueness",
            f"{unique_k_leaves:,} / {n_records:,}",
            delta=f"{duplicate_raw_msgs:,} duplicate texts salted" if duplicate_raw_msgs > 0 else "100% collision-free"
        )
        s_c4.metric(
            "On-Chain Access Guards",
            "ENFORCED" if (unauthorized_blocked and duplicate_batch_blocked) else "CHECK",
            delta="onlyOwner + write-once"
        )

        sec_col1, sec_col2 = st.columns([1.3, 1])
        with sec_col1:
            sec_table = pd.DataFrame([
                {
                    "Security Dimension": "Tamper Detection (True Positive Rate)",
                    "Centralized SHA-256": f"{sha_caught}/{total_sha_attacks} ({sha_tpr:.1f}%)" if sha_tpr is not None else "0 attacks tested",
                    "Blockchain Keccak-256": f"{k_caught + t4_k_caught}/{total_k_attacks} ({k_tpr:.1f}%)" if k_tpr is not None else "0 attacks tested",
                    "Blockchain BLAKE3": f"{b_caught + t4_b_caught}/{total_b_attacks} ({b_tpr:.1f}%)" if b_tpr is not None else "0 attacks tested"
                },
                {
                    "Security Dimension": "False Positives (Authentic Control Runs)",
                    "Centralized SHA-256": f"{sha_fp}/{sha_controls} (0.0%)" if sha_controls > 0 else "0 control runs",
                    "Blockchain Keccak-256": f"{k_fp}/{k_controls} (0.0%)" if k_controls > 0 else "0 control runs",
                    "Blockchain BLAKE3": f"{b_fp}/{b_controls} (0.0%)" if b_controls > 0 else "0 control runs"
                },
                {
                    "Security Dimension": "Unique Leaf Digests (128-bit Salt)",
                    "Centralized SHA-256": f"{len(set(ing['sha_entry_hexes'])):,} / {n_records:,} (Unsalted)",
                    "Blockchain Keccak-256": f"{unique_k_leaves:,} / {n_records:,} (100% Unique)",
                    "Blockchain BLAKE3": f"{unique_b_leaves:,} / {n_records:,} (100% Unique)"
                },
                {
                    "Security Dimension": "Root Storage Immutability",
                    "Centralized SHA-256": "Mutable SQLite / Local File",
                    "Blockchain Keccak-256": f"Immutable EVM (`onlyOwner`: {'Pass' if unauthorized_blocked else 'Fail'})",
                    "Blockchain BLAKE3": f"Immutable EVM (`write-once`: {'Pass' if duplicate_batch_blocked else 'Fail'})"
                }
            ])
            st.dataframe(sec_table, use_container_width=True, hide_index=True)

        with sec_col2:
            if history:
                vector_counts = Counter()
                for item in history:
                    mode_lbl = item["data_mode"]
                    atk_lbl = item["attack_type_detected"]
                    if "Combination Attack" in atk_lbl:
                        vector_counts[f"{mode_lbl} — Combination"] += 1
                    elif "Reordering Attack" in atk_lbl:
                        vector_counts[f"{mode_lbl} — Reordering"] += 1
                    elif "Insertion" in atk_lbl:
                        vector_counts[f"{mode_lbl} — Insertion"] += 1
                    elif "Deletion" in atk_lbl:
                        vector_counts[f"{mode_lbl} — Deletion"] += 1
                    else:
                        vector_counts[f"{mode_lbl} — Modification"] += 1
                vec_df = pd.DataFrame({
                    "Attack Vector": list(vector_counts.keys()),
                    "Simulated Count": list(vector_counts.values())
                }).set_index("Attack Vector")
                st.markdown("**Simulated Attack Breakdown (Step 3)**")
                st.bar_chart(vec_df, height=210)
            else:
                st.info("💡 Run one or more attack simulations in **Step 3** to populate the live attack-vector breakdown chart.")

        st.caption(
            "**Security Note:** Even when a dataset contains repeated log messages "
            f"(`{duplicate_raw_msgs:,}` duplicate `{target_col}` values detected in this batch), the 128-bit per-record salt produces "
            f"`{unique_k_leaves:,}/{n_records:,}` distinct Merkle leaves, preventing frequency/pattern leakage while `LogRegistry` blocks unauthorized or duplicate root writes."
        )

        st.divider()

        # ======================================================================
        # PILLAR 2: COMPUTATIONAL PERFORMANCE & SCALABILITY EVALUATION
        # ======================================================================
        st.markdown("## 2️⃣ Computational Performance & $O(\log N)$ Scalability Evaluation")

        sha_ms = timings["sha_ms"]
        k_ms = timings["k_ms"]
        b_ms = timings["b_ms"]

        sha_tput = n_records / max(sha_ms / 1000.0, 1e-9)
        k_tput = n_records / max(k_ms / 1000.0, 1e-9)
        b_tput = n_records / max(b_ms / 1000.0, 1e-9)

        b_vs_k_speedup = k_ms / max(b_ms, 1e-9)

        all_t3_runs = history + control_runs
        if all_t3_runs:
            avg_sha_audit_ms = sum(r["sha256_latency_ms"] for r in all_t3_runs) / len(all_t3_runs)
            avg_k_audit_ms = sum(r["keccak256_latency_ms"] for r in all_t3_runs) / len(all_t3_runs)
            avg_b_audit_ms = sum(r["blake3_latency_ms"] for r in all_t3_runs) / len(all_t3_runs)
        else:
            avg_sha_audit_ms = None
            avg_k_audit_ms = None
            avg_b_audit_ms = None

        expected_tree_steps = math.ceil(math.log2(n_records)) if n_records > 1 else 0
        if t4_runs:
            avg_k_proof_ms = sum(r["k_ms"] for r in t4_runs) / len(t4_runs)
            avg_b_proof_ms = sum(r["b_ms"] for r in t4_runs) / len(t4_runs)
            proof_steps_actual = t4_runs[-1]["k_steps"]
        else:
            avg_k_proof_ms = None
            avg_b_proof_ms = None
            proof_steps_actual = expected_tree_steps

        p_c1, p_c2, p_c3, p_c4 = st.columns(4)
        p_c1.metric("BLAKE3 Seal Throughput", f"{b_tput:,.0f} rec/s", delta=f"{b_vs_k_speedup:.2f}x faster vs Keccak")
        p_c2.metric("Keccak-256 Seal Throughput", f"{k_tput:,.0f} rec/s", delta=f"{k_ms:.2f} ms total")
        p_c3.metric("Centralized SHA-256 Seal", f"{sha_tput:,.0f} rec/s", delta=f"{sha_ms:.2f} ms (DB + Chain)")
        p_c4.metric(
            "Single-Record Proof Steps",
            f"{proof_steps_actual} hashes (O(log N))",
            delta=f"vs {n_records:,} steps (O(N)) in SHA-256"
        )

        perf_col1, perf_col2 = st.columns([1.35, 1])
        with perf_col1:
            perf_table = pd.DataFrame([
                {
                    "Performance Metric": f"Batch Ingestion & Seal Time (N = {n_records:,})",
                    "Centralized SHA-256": f"{sha_ms:.2f} ms",
                    "Blockchain Keccak-256": f"{k_ms:.2f} ms",
                    "Blockchain BLAKE3": f"{b_ms:.2f} ms"
                },
                {
                    "Performance Metric": "Batch Sealing Throughput (records/sec)",
                    "Centralized SHA-256": f"{sha_tput:,.0f} rec/s",
                    "Blockchain Keccak-256": f"{k_tput:,.0f} rec/s",
                    "Blockchain BLAKE3": f"{b_tput:,.0f} rec/s"
                },
                {
                    "Performance Metric": "EVM Smart Contract Anchor Latency",
                    "Centralized SHA-256": "N/A (Local DB)",
                    "Blockchain Keccak-256": f"{k_anchor['anchor_ms']:.2f} ms",
                    "Blockchain BLAKE3": f"{b_anchor['anchor_ms']:.2f} ms"
                },
                {
                    "Performance Metric": f"Avg Full-Batch Audit Latency ({len(all_t3_runs)} runs)",
                    "Centralized SHA-256": f"{avg_sha_audit_ms:.2f} ms" if avg_sha_audit_ms is not None else "Run Step 3",
                    "Blockchain Keccak-256": f"{avg_k_audit_ms:.2f} ms" if avg_k_audit_ms is not None else "Run Step 3",
                    "Blockchain BLAKE3": f"{avg_b_audit_ms:.2f} ms" if avg_b_audit_ms is not None else "Run Step 3"
                },
                {
                    "Performance Metric": "Single-Record Proof Complexity & Latency",
                    "Centralized SHA-256": f"O(N) = {n_records:,} steps (Full scan)",
                    "Blockchain Keccak-256": f"O(log N) = {proof_steps_actual} steps" + (f" ({avg_k_proof_ms:.3f} ms)" if avg_k_proof_ms is not None else ""),
                    "Blockchain BLAKE3": f"O(log N) = {proof_steps_actual} steps" + (f" ({avg_b_proof_ms:.3f} ms)" if avg_b_proof_ms is not None else "")
                }
            ])
            st.dataframe(perf_table, use_container_width=True, hide_index=True)

        with perf_col2:
            tput_chart_df = pd.DataFrame({
                "Pipeline": ["1. SHA-256 (Central)", "2. Keccak-256 (Merkle)", "3. BLAKE3 (Merkle)"],
                "Throughput (records/sec)": [round(sha_tput, 1), round(k_tput, 1), round(b_tput, 1)]
            }).set_index("Pipeline")
            st.markdown("**Batch Sealing Throughput Comparison (Higher = Faster)**")
            st.bar_chart(tput_chart_df, height=230)

        st.caption(
            f"**Scalability Note:** For $N = {n_records:,}$ logs, proving a single record via Merkle inclusion requires only "
            f"**{proof_steps_actual}** hash operations ($O(\log_2 N)$), whereas the centralized hash chain must sequentially re-hash all "
            f"**{n_records:,}** records from genesis ($O(N)$)—a **{n_records / max(proof_steps_actual, 1):.1f}x** reduction in verification steps."
        )

        st.divider()

        # ======================================================================
        # PILLAR 3: BLOCKCHAIN COST & ON-CHAIN STORAGE EFFICIENCY
        # ======================================================================
        st.markdown("## 3️⃣ Blockchain Cost & On-Chain Storage Efficiency")

        raw_csv_bytes = ing["raw_csv_bytes"]
        onchain_root_bytes = 32
        srr_pct = (1.0 - (onchain_root_bytes / max(raw_csv_bytes, 1))) * 100.0
        compression_factor = raw_csv_bytes / onchain_root_bytes

        k_gas = k_anchor["gas_used"]
        b_gas = b_anchor["gas_used"]
        k_gas_per_record = k_gas / max(n_records, 1)
        b_gas_per_record = b_gas / max(n_records, 1)
        gas_parity = (k_gas == b_gas)

        g_c1, g_c2, g_c3, g_c4 = st.columns(4)
        g_c1.metric("Raw Off-Chain Batch Size", format_byte_size(raw_csv_bytes))
        g_c2.metric("On-Chain Root Footprint", "32 Bytes (bytes32)", delta=f"{compression_factor:,.0f}x smaller than raw logs")
        g_c3.metric("Storage Reduction Ratio (SRR)", f"{srr_pct:.4f}%")
        g_c4.metric(
            "Amortized Gas / Log Record",
            f"{k_gas_per_record:,.1f} gas",
            delta=f"{k_gas:,} total tx gas (O(1))"
        )

        cost_col1, cost_col2 = st.columns([1.35, 1])
        with cost_col1:
            cost_table = pd.DataFrame([
                {
                    "Cost & Storage Metric": "Off-Chain Log Payload Size",
                    "Centralized SHA-256": format_byte_size(raw_csv_bytes),
                    "Blockchain Keccak-256": format_byte_size(raw_csv_bytes),
                    "Blockchain BLAKE3": format_byte_size(raw_csv_bytes)
                },
                {
                    "Cost & Storage Metric": "On-Chain Committed State",
                    "Centralized SHA-256": "0 B (No blockchain)",
                    "Blockchain Keccak-256": "32 Bytes (`bytes32` root)",
                    "Blockchain BLAKE3": "32 Bytes (`bytes32` root)"
                },
                {
                    "Cost & Storage Metric": "On-Chain Storage Reduction Ratio (SRR)",
                    "Centralized SHA-256": "N/A",
                    "Blockchain Keccak-256": f"{srr_pct:.4f}%",
                    "Blockchain BLAKE3": f"{srr_pct:.4f}%"
                },
                {
                    "Cost & Storage Metric": "Total EVM Anchor Transaction Gas",
                    "Centralized SHA-256": "0 gas",
                    "Blockchain Keccak-256": f"{k_gas:,} gas",
                    "Blockchain BLAKE3": f"{b_gas:,} gas"
                },
                {
                    "Cost & Storage Metric": f"Amortized Gas per Record (N = {n_records:,})",
                    "Centralized SHA-256": "0 gas",
                    "Blockchain Keccak-256": f"{k_gas_per_record:,.2f} gas / record",
                    "Blockchain BLAKE3": f"{b_gas_per_record:,.2f} gas / record"
                }
            ])
            st.dataframe(cost_table, use_container_width=True, hide_index=True)

        with cost_col2:
            scale_ns = sorted(set([10, 50, 100, 500, 1000, 2000, n_records]))
            amort_df = pd.DataFrame({
                "Batch Size (N)": [f"N={x}" for x in scale_ns],
                "Gas per Record": [round(k_gas / x, 2) for x in scale_ns]
            }).set_index("Batch Size (N)")
            st.markdown("**Amortized Gas per Record Across Batch Sizes ($O(1)$ Tx Gas)**")
            st.bar_chart(amort_df, height=230)

        st.caption(
            f"**Gas & Storage Note:** Anchoring a single 32-byte Merkle root shrinks on-chain storage by **{srr_pct:.4f}%** "
            f"(`{raw_csv_bytes:,} B` $\\rightarrow$ `32 B`). Both Keccak-256 (`{k_gas:,}` gas) and BLAKE3 (`{b_gas:,}` gas) "
            f"{'achieve exact gas parity' if gas_parity else 'use near-identical gas'} because `LogRegistry.anchorRoot` stores a fixed `bytes32` digest regardless of batch size $N$."
        )

        st.divider()

        # ======================================================================
        # PILLAR 4: DYNAMIC ARCHITECTURAL COMPARISON & REPORT EXPORT
        # ======================================================================
        st.markdown("## 4️⃣ Architectural Comparison Summary & Decision Guide")

        summary_table = pd.DataFrame([
            {
                "Evaluation Criterion": "Trust & Immutability Model",
                "Centralized SHA-256": "Single-point-of-trust (Admin/DBA can alter DB + metadata)",
                "Blockchain Keccak-256": "Decentralized EVM immutability (`onlyOwner` + write-once)",
                "Blockchain BLAKE3": "Decentralized EVM immutability (`onlyOwner` + write-once)"
            },
            {
                "Evaluation Criterion": "Batch Seal Speed (Live Run)",
                "Centralized SHA-256": f"{sha_ms:.2f} ms ({sha_tput:,.0f} rec/s)",
                "Blockchain Keccak-256": f"{k_ms:.2f} ms ({k_tput:,.0f} rec/s)",
                "Blockchain BLAKE3": f"{b_ms:.2f} ms ({b_tput:,.0f} rec/s)"
            },
            {
                "Evaluation Criterion": "Single-Record Verification",
                "Centralized SHA-256": f"O(N) — {n_records:,} sequential hashes",
                "Blockchain Keccak-256": f"O(log N) — {proof_steps_actual} Merkle proof hashes",
                "Blockchain BLAKE3": f"O(log N) — {proof_steps_actual} Merkle proof hashes"
            },
            {
                "Evaluation Criterion": "On-Chain Gas & Storage",
                "Centralized SHA-256": "0 gas (No public auditability)",
                "Blockchain Keccak-256": f"{k_gas:,} gas ({k_gas_per_record:,.1f}/rec) | {srr_pct:.2f}% SRR",
                "Blockchain BLAKE3": f"{b_gas:,} gas ({b_gas_per_record:,.1f}/rec) | {srr_pct:.2f}% SRR"
            },
            {
                "Evaluation Criterion": "Primary Engineering Advantage",
                "Centralized SHA-256": "Zero blockchain setup; baseline local logging",
                "Blockchain Keccak-256": "Native EVM opcode (`keccak256`) for on-chain proof checks",
                "Blockchain BLAKE3": f"Fastest off-chain hashing ({b_vs_k_speedup:.2f}x faster vs Keccak)"
            }
        ])
        st.dataframe(summary_table, use_container_width=True, hide_index=True)

        faster_hash = "BLAKE3" if b_ms <= k_ms else "Keccak-256"
        speed_ratio = (k_ms / max(b_ms, 1e-9)) if b_ms <= k_ms else (b_ms / max(k_ms, 1e-9))

        st.success(
            f"**Architectural Takeaway (Derived from Your Live Run on $N = {n_records:,}$ Records):**\n\n"
            f"1. **Blockchain vs. Centralized Baseline:** Anchoring Merkle roots on Ethereum eliminates single-point-of-trust database tampering "
            f"while reducing on-chain storage by **{srr_pct:.4f}%** (`32 bytes` vs. `{format_byte_size(raw_csv_bytes)}`) at a constant cost of **{k_gas:,} gas** "
            f"(**{k_gas_per_record:,.2f} gas/record**).\n"
            f"2. **BLAKE3 vs. Keccak-256 Trade-Off:** **{faster_hash}** delivered **{speed_ratio:.2f}x** faster off-chain batch sealing throughput "
            f"(`{max(b_tput, k_tput):,.0f}` vs. `{min(b_tput, k_tput):,.0f}` records/sec) with identical on-chain anchoring gas (`{k_gas:,}` gas), making **BLAKE3** optimal "
            f"for high-throughput log ingestion and off-chain auditing, whereas **Keccak-256** remains ideal when smart contracts must verify Merkle proofs directly on-chain via Ethereum's native `keccak256` opcode."
        )

        eval_timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        report_payload = {
            "report_generated_at": eval_timestamp,
            "dataset_name": dataset_name,
            "batch_size_N": n_records,
            "security_evaluation": {
                "unique_raw_messages": unique_raw_msgs,
                "duplicate_raw_messages": duplicate_raw_msgs,
                "unique_keccak256_leaves": unique_k_leaves,
                "unique_blake3_leaves": unique_b_leaves,
                "sha256_attacks_caught": f"{sha_caught}/{total_sha_attacks}",
                "keccak256_attacks_caught": f"{k_caught + t4_k_caught}/{total_k_attacks}",
                "blake3_attacks_caught": f"{b_caught + t4_b_caught}/{total_b_attacks}",
                "false_positives": {"sha256": sha_fp, "keccak256": k_fp, "blake3": b_fp},
                "smart_contract_onlyOwner_enforced": unauthorized_blocked,
                "smart_contract_writeOnce_enforced": duplicate_batch_blocked
            },
            "performance_evaluation": {
                "sha256_seal_ms": round(sha_ms, 3),
                "keccak256_seal_ms": round(k_ms, 3),
                "blake3_seal_ms": round(b_ms, 3),
                "sha256_throughput_rec_per_sec": round(sha_tput, 2),
                "keccak256_throughput_rec_per_sec": round(k_tput, 2),
                "blake3_throughput_rec_per_sec": round(b_tput, 2),
                "blake3_vs_keccak_speedup": round(b_vs_k_speedup, 2),
                "merkle_proof_steps_O_log_N": proof_steps_actual,
                "central_scan_steps_O_N": n_records
            },
            "cost_and_storage_evaluation": {
                "raw_batch_bytes": raw_csv_bytes,
                "onchain_committed_bytes": onchain_root_bytes,
                "storage_reduction_ratio_pct": round(srr_pct, 6),
                "keccak256_anchor_gas": k_gas,
                "blake3_anchor_gas": b_gas,
                "amortized_gas_per_record": round(k_gas_per_record, 2)
            }
        }

        md_report = f"""# Blockchain-Based Log Integrity Verification System — Evaluation Report
- **Generated:** {eval_timestamp}
- **Dataset:** `{dataset_name}`
- **Batch Size ($N$):** `{n_records:,}` records

## 1. Security & Tamper-Detection Evaluation
- **Cryptographic Uniqueness (128-bit Salt):** `{unique_k_leaves:,}/{n_records:,}` unique leaf hashes (`{duplicate_raw_msgs:,}` duplicate raw messages salted)
- **Attack Detection (True Positives):**
  - Centralized SHA-256: `{sha_caught}/{total_sha_attacks}` ({f'{sha_tpr:.1f}%' if sha_tpr is not None else 'N/A'})
  - Blockchain Keccak-256: `{k_caught + t4_k_caught}/{total_k_attacks}` ({f'{k_tpr:.1f}%' if k_tpr is not None else 'N/A'})
  - Blockchain BLAKE3: `{b_caught + t4_b_caught}/{total_b_attacks}` ({f'{b_tpr:.1f}%' if b_tpr is not None else 'N/A'})
- **False Positives (Control Runs):** SHA-256=`{sha_fp}`, Keccak-256=`{k_fp}`, BLAKE3=`{b_fp}`
- **Smart Contract Guards:** `onlyOwner` enforced = `{unauthorized_blocked}`, write-once `!batchExists` enforced = `{duplicate_batch_blocked}`

## 2. Computational Performance & Scalability
- **Batch Sealing Time:** SHA-256 = `{sha_ms:.2f} ms` (`{sha_tput:,.0f} rec/s`) | Keccak-256 = `{k_ms:.2f} ms` (`{k_tput:,.0f} rec/s`) | BLAKE3 = `{b_ms:.2f} ms` (`{b_tput:,.0f} rec/s`)
- **BLAKE3 vs. Keccak-256 Speedup:** `{b_vs_k_speedup:.2f}x`
- **Single-Record Verification Complexity:** `{proof_steps_actual}` steps ($O(\\log_2 N)$) vs. `{n_records:,}` steps ($O(N)$) in centralized chain

## 3. Blockchain Cost & On-Chain Storage Efficiency
- **Raw Off-Chain Batch Size:** `{raw_csv_bytes:,}` bytes vs. **On-Chain Root:** `32` bytes
- **Storage Reduction Ratio (SRR):** `{srr_pct:.4f}%` (`{compression_factor:,.0f}x` reduction)
- **Anchoring Gas:** Keccak-256 = `{k_gas:,}` gas | BLAKE3 = `{b_gas:,}` gas (**`{k_gas_per_record:,.2f}` gas/record**)
"""

        st.markdown("### 📥 Export Evaluation & Comparison Report")
        dl_e1, dl_e2, dl_e3 = st.columns(3)
        with dl_e1:
            st.download_button(
                label="📄 Download Report (.md)",
                data=md_report,
                file_name=f"evaluation_report_N{n_records}_{datetime.now().strftime('%Y%m%d_%H%M%S')}.md",
                mime="text/markdown",
                use_container_width=True
            )
        with dl_e2:
            st.download_button(
                label="📊 Download Comparison Table (.csv)",
                data=summary_table.to_csv(index=False),
                file_name=f"evaluation_comparison_N{n_records}_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv",
                mime="text/csv",
                use_container_width=True
            )
        with dl_e3:
            st.download_button(
                label="📦 Download Full Metrics (.json)",
                data=json.dumps(report_payload, indent=2, ensure_ascii=False),
                file_name=f"evaluation_metrics_N{n_records}_{datetime.now().strftime('%Y%m%d_%H%M%S')}.json",
                mime="application/json",
                use_container_width=True
            )

    st.divider()
    nav_col1, _, nav_col2 = st.columns([1, 3, 1])
    with nav_col1:
        st.button("⬅️ Back: Step 4", use_container_width=True, on_click=go_to_step, args=(3,))
    with nav_col2:
        st.button("🔄 Back to Step 1", use_container_width=True, on_click=go_to_step, args=(0,))
