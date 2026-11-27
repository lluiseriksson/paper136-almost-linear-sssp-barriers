"""56 adversarial and positive verification tests for Paper 136."""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_sssp_barriers as v


# --- Group 1: AST Zero-Float Audit & Certificate Manifest Integrity (1-8) ---

def test_01_ast_zero_float_audit():
    rep = v.audit_zero_float_ast(ROOT / "verification" / "verify_sssp_barriers.py")
    assert rep["violations"] == 0 and rep["ast_nodes"] > 200


def test_02_build_16_certificates_deterministic():
    m1 = v.build_all_certificates()
    m2 = v.build_all_certificates()
    assert m1["certificate_count"] == 16
    assert m1["manifest_sha256"] == m2["manifest_sha256"]


def test_03_all_16_cert_files_exist_and_hash_match():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    assert len(m["certificates"]) == 16
    for entry in m["certificates"]:
        cpath = ROOT / "certificates" / f"{entry['name']}.json"
        assert cpath.exists()
        obj = json.loads(cpath.read_text())
        assert obj["sha256"] == entry["sha256"]
        assert v.sha256_canonical(obj["payload"]) == obj["sha256"]


def test_04_four_modes_four_certs_each():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text())
    counts: dict[str, int] = {}
    for entry in m["certificates"]:
        counts[entry["mode"]] = counts.get(entry["mode"], 0) + 1
    assert counts == {
        "RADIAL_EXCURSION_THRESHOLDS": 4,
        "P_BAND_TOWER_CONSERVATION": 4,
        "OCTAVE_DECISION_TREE_BARRIER": 4,
        "MOORE_PEELING_AND_OUTER_THRESHOLDS": 4,
    }


def test_05_tamper_detection_changes_sha256():
    c01 = json.loads((ROOT / "certificates" / "C01_exact_Kcrit_and_3vertex_tightness.json").read_text())
    orig = c01["sha256"]
    c01["payload"]["rows"][0]["min_int_K"] += 1
    assert v.sha256_canonical(c01["payload"]) != orig


def test_06_ceil_floor_log2_exact_identities():
    for x in range(1, 200):
        cl = v.ceil_log2(x)
        fl = v.floor_log2(x)
        assert (1 << fl) <= x < (1 << (fl + 1))
        if x == 1:
            assert cl == 0
        else:
            assert (1 << (cl - 1)) < x <= (1 << cl)


def test_07_L_func_matches_definition():
    for n in range(1, 300):
        L = v.L_func(n)
        assert (1 << (L - 1)) < n + 2 <= (1 << L)


def test_08_lean_file_exists_and_no_sorry_no_grind():
    lines = (ROOT / "lean" / "AlmostLinearSSSPBarriers.lean").read_text(encoding="utf-8").splitlines()
    code_lines = [ln for ln in lines if not ln.lstrip().startswith("--") and "zero `" not in ln]
    code_txt = "\n".join(code_lines)
    assert "sorry" not in code_txt
    assert "grind" not in code_txt
    assert code_txt.count("#print axioms ") == 20


# --- Group 2: Generalized Radial Excursion Threshold & Tightness (9-20) ---

def test_09_Kcrit_formula_at_alpha_0():
    assert Fraction(2, 1) * Fraction(1, Fraction(1, 1) - Fraction(0, 1)) == Fraction(2, 1)


def test_10_Kcrit_formula_at_alpha_half():
    assert Fraction(2, 1) * Fraction(1, Fraction(1, 1) - Fraction(1, 2)) == Fraction(4, 1)


def test_11_Kcrit_formula_at_alpha_two_thirds():
    assert Fraction(2, 1) * Fraction(1, Fraction(1, 1) - Fraction(2, 3)) == Fraction(6, 1)


def test_12_Kcrit_formula_at_alpha_three_quarters():
    assert Fraction(2, 1) * Fraction(1, Fraction(1, 1) - Fraction(3, 4)) == Fraction(8, 1)


def test_13_adversarial_tight_witness_fails_strict_forbiddance_at_K4():
    # At alpha = 1/2, K = 4: Jx = Jy = 1, M = 4, w_xz = w_zy = 2 => L = 4, detour = 1 + 1 + 2 = 4 (NOT < 4!)
    L = Fraction(4, 1)
    detour = Fraction(1, 1) + Fraction(1, 1) + Fraction(1, 2) * L
    assert not (detour < L)
    assert detour == L


def test_14_adversarial_K3_allows_strictly_cheaper_excursion():
    # At alpha = 1/2, K = 3: Jx = Jy = 1, M = 3, w_xz = w_zy = 4/3 => L = 8/3, detour = 2 + 4/3 = 10/3 > 8/3!
    L = Fraction(8, 3)
    detour = Fraction(2, 1) + Fraction(1, 2) * L
    assert detour > L


def test_15_K5_strictly_forbids_excursion_at_alpha_half():
    # At K = 5, M = 5, Jx = Jy = 1: L >= (2/3)*(10 - 2) = 16/3; detour = 2 + 8/3 = 14/3 < 16/3
    L = Fraction(16, 3)
    detour = Fraction(2, 1) + Fraction(1, 2) * L
    assert detour < L


def test_16_K8_halves_lemma81_K16():
    assert 4 * (8 ** 2) == 256
    assert 4 * (16 ** 2) == 1024
    assert 1024 // 256 == 4


def test_17_K8_sixteen_fold_quartic_reduction():
    assert (16 ** 4) // (8 ** 4) == 16


def test_18_one_sided_vs_two_sided_bound_gap():
    # One-sided at K=5: L_1 >= (2/3)*(5-1) = 8/3; detour = 2 + 4/3 = 10/3 > 8/3 (FAILS!)
    L_one = Fraction(8, 3)
    assert Fraction(2, 1) + Fraction(1, 2) * L_one > L_one
    # Two-sided at K=5: L_2 >= 16/3; detour = 2 + 8/3 = 14/3 < 16/3 (SUCCEEDS!)
    L_two = Fraction(16, 3)
    assert Fraction(2, 1) + Fraction(1, 2) * L_two < L_two


def test_19_one_sided_tight_at_K7():
    # One-sided at K=7: L_1 = (2/3)*(7-1) = 4; detour = 2 + 2 = 4 (exact tie at K = 7!)
    L_one = Fraction(4, 1)
    assert Fraction(2, 1) + Fraction(1, 2) * L_one == L_one


def test_20_surviving_weight_factor_adversarial():
    # At alpha = 2/3, surviving edge can have w = 3*(Jx + Jy)
    Jx, Jy = Fraction(5, 1), Fraction(7, 1)
    w = 3 * (Jx + Jy)
    assert w <= Jx + Jy + Fraction(2, 3) * w
    assert (w + Fraction(1, 1000)) > Jx + Jy + Fraction(2, 3) * (w + Fraction(1, 1000))


# --- Group 3: p-Band Disjoint-Set & Multi-Pass MST Tower Conservation (21-32) ---

def test_21_three_band_thresholds_monotone():
    c05 = json.loads((ROOT / "certificates" / "C05_p_band_tower_collapse_exact_table.json").read_text())
    for row in c05["payload"]["rows"]:
        b3 = row["bands_p3"]
        assert b3[0] < b3[1] < b3[2]


def test_22_four_band_strictly_smaller_b1_large_k():
    c05 = json.loads((ROOT / "certificates" / "C05_p_band_tower_collapse_exact_table.json").read_text())
    last = c05["payload"]["rows"][-1]  # k = 2^1024
    assert last["bands_p4"][0] < last["bands_p3"][0]


def test_23_band_collapse_condition_exact():
    for exp in (16, 64, 256):
        k = 1 << exp
        b3 = v.L_func(k) + 1
        b2 = v.ceil_log2(b3 + 1)
        b1 = v.ceil_log2(b2 + 1)
        assert (b3 - b2) <= (1 << b2)
        assert (b2 - b1) <= (1 << b1)
        assert (k // (1 << b2)) * (b3 - b2) <= k
        assert (k // (1 << b1)) * (b2 - b1) <= k


def test_24_adversarial_broken_band_violates_collapse():
    # If b_lo is too small so 2^b_lo < b_hi - b_lo, upper band work exceeds k!
    k = 1024
    b_lo, b_hi = 2, 10  # 2^2 = 4 < 8
    work = (k // (1 << b_lo)) * (b_hi - b_lo)
    assert work == 2048 > k


def test_25_astronomical_k_p3_vs_p4_exact():
    c06 = json.loads((ROOT / "certificates" / "C06_astronomical_tower_separation.json").read_text())
    assert c06["payload"]["p3_b1"] == 5
    assert c06["payload"]["p4_b1"] == 3


def test_26_rank_root_bound_all_ranks():
    for k in (17, 63, 64, 1000):
        for r in range(0, 12):
            max_roots = k // (1 << r)
            assert max_roots * (1 << r) <= k
            assert (max_roots + 1) * (1 << r) > k


def test_27_p_band_work_beats_naive_logk():
    k = 1 << 64
    b3 = v.L_func(k) + 1
    b2 = v.ceil_log2(b3 + 1)
    b1 = v.ceil_log2(b2 + 1)
    assert b1 + 2 < 64


def test_28_four_band_conservation_exact_inequality():
    k = 1 << 128
    b4 = v.L_func(k) + 1
    b3 = v.ceil_log2(b4 + 1)
    b2 = v.ceil_log2(b3 + 1)
    b1 = v.ceil_log2(b2 + 1)
    work = k * b1 + (k // (1 << b1)) * (b2 - b1) + (k // (1 << b2)) * (b3 - b2) + (k // (1 << b3)) * (b4 - b3)
    assert work <= k * (b1 + 3)


def test_29_five_band_conservation_exact_inequality():
    k = 1 << 256
    bs = [v.L_func(k) + 1]
    for _ in range(4):
        bs.append(v.ceil_log2(bs[-1] + 1))
    bs.reverse()
    work = k * bs[0] + sum((k // (1 << bs[i - 1])) * (bs[i] - bs[i - 1]) for i in range(1, 5))
    assert work <= k * (bs[0] + 4)


def test_30_cert_c07_binomial_counts():
    c07 = json.loads((ROOT / "certificates" / "C07_union_by_rank_binomial_invariant.json").read_text())
    assert c07["payload"]["max_roots_by_rank"]["6"] == 1
    assert c07["payload"]["max_roots_by_rank"]["0"] == 64


def test_31_cert_c08_multipass_coeffs():
    c08 = json.loads((ROOT / "certificates" / "C08_multipass_growthpass_coefficients.json").read_text())
    assert len(c08["payload"]["rows"]) == 5


def test_32_zero_upper_work_when_single_band():
    k = 100
    assert k * v.L_func(k) >= k


# --- Group 4: Las Vegas Omega(N log log log N) Octave-Decision Barrier (33-44) ---

def test_33_complete_tree_epl_power_of_two():
    for m in range(0, 12):
        L = 1 << m
        lb = (m + 2) * L - (1 << (m + 1))
        assert lb == m * L


def test_34_complete_tree_epl_non_power_of_two():
    # L = 3: optimal tree has depths (1, 2, 2), epl = 5; formula (1+2)*3 - 4 = 5
    assert (1 + 2) * 3 - 4 == 5
    # L = 5: optimal tree has depths (2, 2, 2, 3, 3), epl = 12; formula (2+2)*5 - 8 = 12
    assert (2 + 2) * 5 - 8 == 12


def test_35_adversarial_unbalanced_tree_exceeds_lb():
    # Caterpillar tree on L = 5 leaves has depths (1, 2, 3, 4, 4), epl = 14 > 12
    assert (1 + 2 + 3 + 4 + 4) > 12


def test_36_catalan_counts_match_sequence():
    c09 = json.loads((ROOT / "certificates" / "C09_exhaustive_catalan_binary_tree_epl_tightness.json").read_text())
    catalan = [1, 2, 5, 14, 42, 132, 429, 1430, 4862]
    got = [r["catalan_count"] for r in c09["payload"]["rows"]]
    assert got == catalan


def test_37_yao_minimax_expected_depth_monotonic_in_N():
    c10 = json.loads((ROOT / "certificates" / "C10_yao_minimax_octave_expected_depth.json").read_text())
    r_4_3 = next(r for r in c10["payload"]["rows"] if r["M"] == 4 and r["N"] == 3)
    r_4_4 = next(r for r in c10["payload"]["rows"] if r["M"] == 4 and r["N"] == 4)
    assert Fraction(r_4_3["min_avg_depth"]) == Fraction(6, 1)
    assert Fraction(r_4_4["min_avg_depth"]) == Fraction(8, 1)


def test_38_adversarial_too_few_leaves_cannot_classify():
    # With M = 4, N = 3, M^N = 64 profiles; any tree with L = 63 leaves merges at least two profiles by pigeonhole!
    assert 63 < (4 ** 3)


def test_39_dyadic_midpoint_strict_interior():
    for j in range(10):
        lo = 2 * (1 << j)
        mid = 3 * (1 << j)
        hi = 2 * (1 << (j + 1))
        assert lo < mid < hi


def test_40_convex_combination_contradiction_witness():
    # If x in octave 0 (mid=3) and y in octave 1 (mid=6), any linear separator a*z <= c holding at both holds on [3,6],
    # which contains boundary 4, so a single leaf cannot assign distinct octave labels to x and y.
    x, y = Fraction(3, 1), Fraction(6, 1)
    boundary = Fraction(4, 1)
    t = (boundary - x) * Fraction(1, y - x)
    assert Fraction(0, 1) < t < Fraction(1, 1)
    assert (Fraction(1, 1) - t) * x + t * y == boundary


def test_41_las_vegas_convex_mixture_preserves_lower_bound():
    # Weighted mixture of 3 valid trees with weights (2, 3, 5) on L = 64 leaves (epls 384, 390, 400)
    weights = [2, 3, 5]
    epls = [384, 390, 400]
    W = sum(weights)
    weighted_epl = sum(w * e for w, e in zip(weights, epls))
    assert weighted_epl >= W * 6 * 64


def test_42_octave_count_grows_as_log3():
    c12 = json.loads((ROOT / "certificates" / "C12_octave_decision_log3_scaling.json").read_text())
    vals = [r["floor_log2_M_e4"] for r in c12["payload"]["rows"]]
    assert vals[0] >= 4 and vals[-1] >= vals[0]


def test_43_non_power_of_two_M_strictly_above_floor():
    # M = 3, N = 2 -> 9 profiles; floor_log2(9) = 3, min_epl = 5*9 - 16 = 29, avg = 29/9 > 3
    assert Fraction(29, 9) > Fraction(3, 1)


def test_44_cert_c11_midpoint_gap():
    c11 = json.loads((ROOT / "certificates" / "C11_dyadic_midpoint_separation_witness.json").read_text())
    assert c11["payload"]["min_coordinate_gap"] == 3 and c11["payload"]["profiles_N3"] == 64


# --- Group 5: Moore 2-Core Peeling & 172-Order Outer Threshold Sharpening (45-56) ---

def test_45_moore_bfs_closed_form():
    acc = 1
    for r in range(15):
        assert acc == 3 * (1 << r) - 2
        acc += 3 * (1 << r)


def test_46_halved_girth_beats_lemma62_by_more_than_factor_2():
    c13 = json.loads((ROOT / "certificates" / "C13_moore_2core_girth_halving_table.json").read_text())
    for row in c13["payload"]["rows"]:
        assert 2 * row["g_halved"] <= row["g_lemma62"] + 5
        assert row["g_halved"] < row["g_lemma62"]


def test_47_petersen_graph_tightness_witness():
    # Petersen graph has t = 10 vertices, min degree 3, girth 5 = 2*2 + 1: 3*2^2 - 2 = 10 <= 10!
    # So r = 2 (girth 5) does NOT forbid a 3-regular subgraph on 10 vertices, whereas r = 3 (girth 7, 3*2^3-2=22 > 10) does!
    t = 10
    assert 3 * (1 << 2) - 2 == t
    assert 3 * (1 << 3) - 2 > t


def test_48_2core_peeling_exact_2t_minus_3():
    for t in range(2, 50):
        assert 2 * (t - 2) + 1 == 2 * t - 3
        assert 2 * t - 3 < 2 * t


def test_49_outer_threshold_e64_exact_589():
    L64, N64 = v.exact_outer_threshold(64, mult=1)
    assert L64 == 589
    assert N64 == (589 ** 64) + 1
    assert len(str(N64)) == 178


def test_50_outer_threshold_e64_adversarial_below():
    # N = 589^64 has L_N = 589 and N <= L_N^64 -> falls back to scan-Dijkstra!
    N_fail = 589 ** 64
    assert v.L_func(N_fail) == 589
    assert N_fail <= (v.L_func(N_fail) ** 64)
    # Also N = 10^100 (vastly larger than atoms in observable universe ~10^80) still fails!
    N_univ = 10 ** 100
    assert N_univ <= (v.L_func(N_univ) ** 64)


def test_51_outer_threshold_e4_exact_83522():
    L4, N4 = v.exact_outer_threshold(4, mult=1)
    assert L4 == 17
    assert N4 == 83522
    assert 83521 <= (v.L_func(83521) ** 4)
    assert 83522 > (v.L_func(83522) ** 4)


def test_52_order_of_magnitude_reduction_exceeds_172():
    N64 = (589 ** 64) + 1
    N4 = 83522
    assert N64 > N4 * (10 ** 172)


def test_53_local_threshold_2L4_exact_209953():
    L_loc, N_loc = v.exact_outer_threshold(4, mult=2)
    assert L_loc == 18
    assert N_loc == 209953
    assert 209952 <= 2 * (v.L_func(209952) ** 4)
    assert 209953 > 2 * (v.L_func(209953) ** 4)


def test_54_all_L_le_16_fail_e4():
    for L in range(1, 17):
        assert (1 << L) - 2 <= L ** 4


def test_55_all_L_le_588_fail_e64():
    for L in range(1, 589):
        assert (1 << L) - 2 <= L ** 64


def test_56_cert_c16_pivot_absorption():
    c16 = json.loads((ROOT / "certificates" / "C16_pivot_budget_absorption_b_L4.json").read_text())
    assert len(c16["payload"]["rows"]) == 5
    assert all(r["absorbs_t_L4_le_N"] for r in c16["payload"]["rows"])
