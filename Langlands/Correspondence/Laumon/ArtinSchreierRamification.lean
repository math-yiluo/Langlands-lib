import Langlands.LocalFactor.Ramification.Herbrand.GeneralFinite
import Langlands.LocalField.LaurentSeries
import Langlands.FieldTheory.FiniteFieldLangKernel

/-!
# Ramification of the Artin–Schreier–Lang extension `u^q − u = c/t`

Let `k₀ ⊆ k` be finite fields, `q = #k₀`, `c ∈ k` nonzero, and let `F` be a field extension of
`k((t))` with an extension valuation, generated over `k((t))` by `π = x⁻¹` for a root `x` of
`x^q − x = c/t`. This module computes the ramification of `F/k((t))` directly from
valuations (Serre, *Local Fields*, IV §2, Exercise 5, for `X^p − X = y` with `v(y) = −1`):

* `v(x) > 1` and `v(x)^q = v(c/t)` (multiplicative valuations, `v(t) < 1`), so `π` has
  valuation `v(π) < 1` and every nonzero Laurent series has valuation a power of `v(π)^q`;
* every element of `F` is `Σ_{i<q} a_i π^i` with `a_i ∈ k((t))`, since `π` is a root of the
  monic polynomial `X^q + s⁻¹ X^(q−1) − s⁻¹`, `s = c/t`; a term `a_i π^i` with `a_i ≠ 0` has
  valuation `v(π)^(q n + i)` for some integer `n`, so the nonzero terms have pairwise distinct
  valuations and a sum with some nonzero coefficient has the largest valuation among its
  nonzero terms; hence `v(π)` generates the value group of `F` and `π` generates the maximal
  ideal;
* an automorphism `σ` moves `x` to `x + a`, `a ∈ k₀`, and `σπ − π = −a π σ(π)`, of valuation
  `v(π)²` when `a ≠ 0`; on integral elements `σ − 1` moves by at most `v(σπ − π)`.

Hence the lower groups satisfy `G_1 = Gal(F/k((t)))` and `G_2 = 1`
(`lowerRamificationGroup_one_eq_top`, `lowerRamificationGroup_two_eq_bot`), Herbrand's function
has `φ(1) = 1` (`herbrandPhi_one_eq_one`), and the upper groups satisfy `G^1 = Gal(F/k((t)))`
and `G^v = 1` for `v > 1` (`upperRamificationGroup_one_eq_top`,
`upperRamificationGroup_eq_bot_of_one_lt`).
-/

noncomputable section

open Polynomial ValuativeRel IsLocalRing

namespace Langlands.Henniart.Laumon

section Expansion

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] [ValuativeRel F]
  {q : ℕ} {π : F} {γ : ValueGroupWithZero F}

/-- For `γ > 0`, if every nonzero element of `K` has valuation a power of `γ^q` and `π` has
valuation `γ`, then a term `a π^i` with nonzero coefficient `a` has valuation `γ^(q n + i)`, where
`v(a) = γ^(q n)`. -/
theorem valuation_term_eq_zpow (hγ0 : 0 < γ)
    (hK : ∀ a : K, a ≠ 0 → ∃ n : ℤ, valuation F (algebraMap K F a) = γ ^ ((q : ℤ) * n))
    (hπ : valuation F π = γ) {a : K} (ha : a ≠ 0) (i : ℕ) :
    ∃ n : ℤ, valuation F (algebraMap K F a) = γ ^ ((q : ℤ) * n) ∧
      valuation F (algebraMap K F a * π ^ i) = γ ^ ((q : ℤ) * n + i) := by
  obtain ⟨n, hn⟩ := hK a ha
  refine ⟨n, hn, ?_⟩
  rw [map_mul, map_pow, hn, hπ, zpow_add₀ hγ0.ne', zpow_natCast]

/-- Under the hypotheses of `valuation_term_eq_zpow` and `γ < 1`, terms `a π^i` and `b π^j` with
nonzero coefficients `a, b` and distinct exponents `i ≠ j` below `q` have distinct valuations. -/
theorem valuation_term_ne (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK : ∀ a : K, a ≠ 0 → ∃ n : ℤ, valuation F (algebraMap K F a) = γ ^ ((q : ℤ) * n))
    (hπ : valuation F π = γ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hi : i < q)
    (hj : j < q) (hij : i ≠ j) :
    valuation F (algebraMap K F a * π ^ i) ≠ valuation F (algebraMap K F b * π ^ j) := by
  obtain ⟨n, -, hn⟩ := valuation_term_eq_zpow hγ0 hK hπ ha i
  obtain ⟨m, -, hm⟩ := valuation_term_eq_zpow hγ0 hK hπ hb j
  rw [hn, hm]
  intro h
  have h' := zpow_right_injective₀ hγ0 hγ1.ne h
  apply hij
  have hmod : ∀ (r : ℤ) (l : ℕ), l < q → ((q : ℤ) * r + l) % q = l := by
    intro r l hl
    rw [add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hl)
  have := congrArg (· % (q : ℤ)) h'
  rw [hmod n i hi, hmod m j hj] at this
  exact_mod_cast this

/-- Under the hypotheses of `valuation_term_ne`, if some coefficient `a_i` with `i < q` is
nonzero, then `y = Σ_{i<q} a_i π^i` has the largest valuation among its nonzero terms: it equals
`v(a_j π^j)` for some `j < q` with `a_j ≠ 0`, and bounds the valuation of every term. Zero terms
have valuation `0`; the nonzero terms have pairwise distinct valuations. -/
theorem exists_valuation_sum_eq (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK : ∀ a : K, a ≠ 0 → ∃ n : ℤ, valuation F (algebraMap K F a) = γ ^ ((q : ℤ) * n))
    (hπ : valuation F π = γ) (a : ℕ → K) (hne : ∃ i < q, a i ≠ 0) :
    ∃ j < q, a j ≠ 0 ∧
      valuation F (∑ i ∈ Finset.range q, algebraMap K F (a i) * π ^ i) =
        valuation F (algebraMap K F (a j) * π ^ j) ∧
      ∀ i < q, valuation F (algebraMap K F (a i) * π ^ i) ≤
        valuation F (∑ i ∈ Finset.range q, algebraMap K F (a i) * π ^ i) := by
  classical
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact hγ0.ne' hπ.symm
  set S := (Finset.range q).filter (fun i => a i ≠ 0) with hSdef
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hai⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hai⟩⟩
  obtain ⟨j, hjS, hjmax⟩ :=
    S.exists_max_image (fun i => valuation F (algebraMap K F (a i) * π ^ i)) hS
  obtain ⟨hjr, hja⟩ := Finset.mem_filter.mp hjS
  have hjq : j < q := Finset.mem_range.mp hjr
  have hfj : valuation F (algebraMap K F (a j) * π ^ j) ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr hja) (pow_ne_zero _ hπ0)
  have hlt : ∀ i ∈ Finset.range q \ {j}, valuation F (algebraMap K F (a i) * π ^ i) <
      valuation F (algebraMap K F (a j) * π ^ j) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    by_cases hai : a i = 0
    · rw [hai, map_zero, zero_mul, map_zero]
      exact zero_lt_iff.mpr hfj
    · exact lt_of_le_of_ne (hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hai⟩))
        (valuation_term_ne hγ0 hγ1 hK hπ hai hja hi.1 hjq hi.2)
  have heq := Valuation.map_sum_eq_of_lt (valuation F) hjr hlt
  refine ⟨j, hjq, hja, heq, fun i hi => ?_⟩
  rw [heq]
  by_cases hai : a i = 0
  · rw [hai, map_zero, zero_mul, map_zero]
    exact zero_le
  · exact hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hai⟩)

/-- Every nonzero sum `Σ_{i<q} a_i π^i` has valuation an integral power of `γ`. -/
theorem exists_valuation_sum_eq_zpow (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK : ∀ a : K, a ≠ 0 → ∃ n : ℤ, valuation F (algebraMap K F a) = γ ^ ((q : ℤ) * n))
    (hπ : valuation F π = γ) (a : ℕ → K)
    (hy : ∑ i ∈ Finset.range q, algebraMap K F (a i) * π ^ i ≠ 0) :
    ∃ m : ℤ, valuation F (∑ i ∈ Finset.range q, algebraMap K F (a i) * π ^ i) = γ ^ m := by
  have hne : ∃ i < q, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi), map_zero,
      zero_mul])
  obtain ⟨j, hj, haj, heq, -⟩ := exists_valuation_sum_eq hγ0 hγ1 hK hπ a hne
  obtain ⟨n, -, hn⟩ := valuation_term_eq_zpow hγ0 hK hπ haj j
  exact ⟨_, heq.trans hn⟩

/-- If `Σ_{i<q} a_i π^i` is integral, so is every coefficient `a_i`. -/
theorem valuation_coeff_le_one (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK : ∀ a : K, a ≠ 0 → ∃ n : ℤ, valuation F (algebraMap K F a) = γ ^ ((q : ℤ) * n))
    (hπ : valuation F π = γ) (a : ℕ → K)
    (hy : valuation F (∑ i ∈ Finset.range q, algebraMap K F (a i) * π ^ i) ≤ 1) {i : ℕ}
    (hi : i < q) : valuation F (algebraMap K F (a i)) ≤ 1 := by
  by_cases hai : a i = 0
  · rw [hai, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, -, -, -, hmax⟩ := exists_valuation_sum_eq hγ0 hγ1 hK hπ a ⟨i, hi, hai⟩
  obtain ⟨n, hn, hni⟩ := valuation_term_eq_zpow hγ0 hK hπ hai i
  have h1 : γ ^ ((q : ℤ) * n + i) ≤ 1 := hni ▸ (hmax i hi).trans hy
  rw [zpow_le_one_iff_right_of_lt_one₀ hγ0 hγ1] at h1
  have hn0 : 0 ≤ n := by
    by_contra hn0
    push Not at hn0
    have : (q : ℤ) * n ≤ -(q : ℤ) := by nlinarith
    have : (i : ℤ) < q := by exact_mod_cast hi
    linarith
  rw [hn, zpow_le_one_iff_right_of_lt_one₀ hγ0 hγ1]
  positivity

end Expansion

section Laurent

attribute [local instance] LocalField.Laurent.valuativeRel

variable {k : Type*} [Field k]

/-- A valuation takes the value `1` on every root of unity. -/
theorem valuation_eq_one_of_pow_eq_one {R Γ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ]
    (v : Valuation R Γ) {y : R} {N : ℕ} (hN : N ≠ 0) (hy : y ^ N = 1) : v y = 1 := by
  have h : v y ^ N = 1 := by rw [← map_pow, hy, map_one]
  rcases lt_trichotomy (v y) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 hN).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 hN).ne'

/-- Over a finite field `k`, the pole `c/t` with `c ≠ 0` has `t`-adic valuation `exp 1`. -/
theorem valued_single_neg_one [Finite k] {c : k} (hc : c ≠ 0) :
    Valued.v (HahnSeries.single (-1 : ℤ) c : LaurentSeries k) = WithZero.exp (1 : ℤ) := by
  have := Fintype.ofFinite k
  have h : (HahnSeries.single (-1 : ℤ) c : LaurentSeries k) =
      HahnSeries.C c * HahnSeries.single (-1 : ℤ) 1 := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hC : Valued.v (HahnSeries.C c : LaurentSeries k) = 1 := by
    refine valuation_eq_one_of_pow_eq_one Valued.v (N := Fintype.card k - 1)
      (Nat.sub_ne_zero_of_lt Fintype.one_lt_card) ?_
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one]
  rw [h, map_mul, hC, one_mul, LaurentSeries.valuation_single_zpow, neg_neg]

variable {F : Type*} [Field F] [Algebra (LaurentSeries k) F] [ValuativeRel F]
  [ValuativeExtension (LaurentSeries k) F]

/-- An extension valuation compares images of Laurent series as the `t`-adic valuation does. -/
theorem valuation_algebraMap_le_iff (a b : LaurentSeries k) :
    valuation F (algebraMap (LaurentSeries k) F a) ≤
        valuation F (algebraMap (LaurentSeries k) F b) ↔
      Valued.v a ≤ Valued.v b := by
  rw [← (valuation F).vle_iff_le, ValuativeExtension.vle_iff_vle, LocalField.Laurent.vle_iff]

/-- An extension valuation compares images of Laurent series strictly as the `t`-adic
valuation does. -/
theorem valuation_algebraMap_lt_iff (a b : LaurentSeries k) :
    valuation F (algebraMap (LaurentSeries k) F a) <
        valuation F (algebraMap (LaurentSeries k) F b) ↔
      Valued.v a < Valued.v b := by
  rw [← not_le, ← not_le, valuation_algebraMap_le_iff]

/-- Images of Laurent series have equal extension valuations exactly when they have equal
`t`-adic valuations. -/
theorem valuation_algebraMap_eq_iff (a b : LaurentSeries k) :
    valuation F (algebraMap (LaurentSeries k) F a) =
        valuation F (algebraMap (LaurentSeries k) F b) ↔
      Valued.v a = Valued.v b := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_algebraMap_le_iff, valuation_algebraMap_le_iff]

/-- If `s` has `t`-adic valuation `exp 1`, every nonzero Laurent series has extension
valuation an integral power of that of `s`. -/
theorem exists_valuation_algebraMap_eq_zpow {s : LaurentSeries k}
    (hs : Valued.v s = WithZero.exp (1 : ℤ)) {a : LaurentSeries k} (ha : a ≠ 0) :
    ∃ m : ℤ, valuation F (algebraMap (LaurentSeries k) F a) =
      valuation F (algebraMap (LaurentSeries k) F s) ^ m := by
  refine ⟨WithZero.log (Valued.v a), ?_⟩
  rw [← map_zpow₀ (valuation F), ← map_zpow₀ (algebraMap (LaurentSeries k) F),
    valuation_algebraMap_eq_iff, map_zpow₀, hs, ← WithZero.exp_zsmul, smul_eq_mul, mul_one,
    WithZero.exp_log ((_root_.map_ne_zero _).mpr ha)]

end Laurent

section Root

attribute [local instance] LocalField.Laurent.valuativeRel

variable {k₀ : Type*} [Field k₀] [Finite k₀] {k : Type*} [Field k] [Finite k] [Algebra k₀ k]
  {F : Type*} [Field F] [Algebra (LaurentSeries k) F]

variable (k₀ k F) in
/-- The constants `k₀ → k → k((t)) → F`. -/
def laurentConstMap : k₀ →+* F :=
  (algebraMap (LaurentSeries k) F).comp ((HahnSeries.C : k →+* LaurentSeries k).comp
    (algebraMap k₀ k))

variable {c : k} {x : F}

omit [Finite k] [Algebra k₀ k] in
/-- A root of `x^q − x = c/t` with `c ≠ 0` is nonzero. -/
theorem root_ne_zero (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c)) :
    x ≠ 0 := by
  have h0 : algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff (algebraMap (LaurentSeries k) F)
      (algebraMap (LaurentSeries k) F).injective, HahnSeries.single_eq_zero_iff]
    exact hc
  rintro rfl
  apply h0
  rw [← hx, zero_pow (Nat.card_pos (α := k₀)).ne', sub_zero]

omit [Finite k] in
/-- A `k((t))`-automorphism moves a root of `x^q − x = c/t` by a constant of `k₀`. -/
theorem exists_algEquiv_root_eq_add
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (σ : F ≃ₐ[LaurentSeries k] F) : ∃ a : k₀, σ x = x + laurentConstMap k₀ k F a := by
  have hσx : σ x ^ Nat.card k₀ - σ x =
      algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c) := by
    rw [← map_pow, ← map_sub, hx, σ.commutes]
  obtain ⟨a, ha⟩ :=
    FieldTheory.exists_eq_sub_of_pow_card_sub_eq (laurentConstMap k₀ k F) hx hσx
  exact ⟨a, by rw [ha]; ring⟩

omit [Finite k] [Algebra k₀ k] in
/-- When `F` is generated by `π = x⁻¹`, every element is `Σ_{i<q} a_i π^i`: `π` is a root of
the monic polynomial `X^q + s⁻¹ X^(q−1) − s⁻¹` of degree `q`, `s = c/t`. -/
theorem exists_eq_sum_inv_root_pow (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) (y : F) :
    ∃ a : ℕ → LaurentSeries k,
      y = ∑ i ∈ Finset.range (Nat.card k₀), algebraMap (LaurentSeries k) F (a i) * x⁻¹ ^ i := by
  obtain ⟨p, rfl⟩ := hgen y
  have hx0 := root_ne_zero hc hx
  have hq : 1 < Nat.card k₀ := Finite.one_lt_card
  set s : LaurentSeries k := HahnSeries.single (-1) c with hs_def
  have hs0 : s ≠ 0 := by rw [hs_def, ne_eq, HahnSeries.single_eq_zero_iff]; exact hc
  have hS0 : algebraMap (LaurentSeries k) F s ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap _ F).injective).mpr hs0
  set r : (LaurentSeries k)[X] := C s⁻¹ * X ^ (Nat.card k₀ - 1) - C s⁻¹ with hr_def
  have hr : r.degree < (Nat.card k₀ : WithBot ℕ) := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.sub_lt (by omega) one_pos)
    · exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < Nat.card k₀))
  have hmon : (X ^ Nat.card k₀ + r).Monic := monic_X_pow_add hr
  have hdeg : (X ^ Nat.card k₀ + r).natDegree = Nat.card k₀ := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hroot : aeval x⁻¹ (X ^ Nat.card k₀ + r) = 0 := by
    obtain ⟨n, hn⟩ : ∃ n, Nat.card k₀ = n + 1 := ⟨Nat.card k₀ - 1, by omega⟩
    simp only [hr_def, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_inv₀]
    rw [hn, Nat.add_sub_cancel, pow_succ]
    rw [hn, pow_succ] at hx
    set S := algebraMap (LaurentSeries k) F s
    have e1 : x⁻¹ ^ n * x ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
    have e2 : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0
    have e3 : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0
    have h : (x⁻¹ ^ n * x⁻¹ + (S⁻¹ * x⁻¹ ^ n - S⁻¹)) * (S * (x ^ n * x)) = 0 := by
      linear_combination (S * (x⁻¹ * x) + x) * e1 + S * e2 +
        (x⁻¹ ^ n * x ^ n * x - x ^ n * x) * e3 - hx
    exact (mul_eq_zero.mp h).resolve_right
      (mul_ne_zero hS0 (mul_ne_zero (pow_ne_zero _ hx0) hx0))
  refine ⟨(p %ₘ (X ^ Nat.card k₀ + r)).coeff, ?_⟩
  rw [← aeval_modByMonic_eq_self_of_root hroot, aeval_eq_sum_range' (n := Nat.card k₀) _ x⁻¹]
  · simp_rw [Algebra.smul_def]
  · refine (natDegree_modByMonic_lt p hmon fun h => ?_).trans_eq hdeg
    rw [h, natDegree_one] at hdeg
    omega

variable [ValuativeRel F] [ValuativeExtension (LaurentSeries k) F]

omit [Finite k₀] [Field k₀] [Algebra k₀ k] in
/-- For `c ≠ 0` the pole `c/t` has valuation `> 1` in `F`. -/
theorem one_lt_valuation_algebraMap_single (hc : c ≠ 0) :
    1 < valuation F (algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c)) := by
  have := (valuation_algebraMap_lt_iff (F := F) 1 (HahnSeries.single (-1) c)).mpr (by
    rw [map_one, valued_single_neg_one hc, WithZero.one_lt_exp_iff]
    exact one_pos)
  rwa [map_one, map_one] at this

omit [Algebra k₀ k] [Field k₀] [Finite k₀] in
/-- A root of `x^q − x = c/t`, `c ≠ 0`, has valuation `> 1`. -/
theorem one_lt_valuation_root (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c)) :
    1 < valuation F x := by
  by_contra h
  push Not at h
  have h1 : valuation F (x ^ Nat.card k₀ - x) ≤ 1 :=
    (valuation F).map_sub_le (by rw [map_pow]; exact pow_le_one₀ zero_le h) h
  rw [hx] at h1
  exact absurd h1 (one_lt_valuation_algebraMap_single hc).not_ge

omit [Algebra k₀ k] in
/-- `v(x)^q = v(c/t)`. -/
theorem valuation_root_pow (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c)) :
    valuation F x ^ Nat.card k₀ =
      valuation F (algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c)) := by
  have h1 := one_lt_valuation_root hc hx
  have hq : 1 < Nat.card k₀ := Finite.one_lt_card
  rw [← hx, (valuation F).map_sub_eq_of_lt_left, map_pow]
  rw [map_pow]
  exact lt_self_pow₀ h1 hq

omit [Algebra k₀ k] [Finite k] [ValuativeExtension (LaurentSeries k) F] in
/-- `π = x⁻¹` has positive valuation. -/
theorem valuation_inv_root_pos (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c)) :
    0 < valuation F x⁻¹ :=
  zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (inv_ne_zero (root_ne_zero hc hx)))

omit [Field k₀] [Finite k₀] [Algebra k₀ k] in
/-- `π = x⁻¹` has valuation `< 1`. -/
theorem valuation_inv_root_lt_one (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c)) :
    valuation F x⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (one_lt_valuation_root hc hx)

omit [Algebra k₀ k] in
/-- Nonzero Laurent series have valuation a power of `v(π)^q`, `π = x⁻¹`. -/
theorem valuation_algebraMap_eq_inv_root_zpow (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    {a : LaurentSeries k} (ha : a ≠ 0) :
    ∃ n : ℤ, valuation F (algebraMap (LaurentSeries k) F a) =
      valuation F x⁻¹ ^ ((Nat.card k₀ : ℤ) * n) := by
  obtain ⟨m, hm⟩ := exists_valuation_algebraMap_eq_zpow (F := F) (valued_single_neg_one hc) ha
  refine ⟨-m, ?_⟩
  rw [hm, ← valuation_root_pow hc hx, map_inv₀, inv_zpow', mul_neg, neg_neg, zpow_mul,
    zpow_natCast]

omit [Finite k] [ValuativeExtension (LaurentSeries k) F] in
/-- The constants of `k₀` have valuation `1` when nonzero. -/
theorem valuation_laurentConstMap {a : k₀} (ha : a ≠ 0) :
    valuation F (laurentConstMap k₀ k F a) = 1 := by
  have := Fintype.ofFinite k₀
  refine valuation_eq_one_of_pow_eq_one _ (N := Fintype.card k₀ - 1)
    (Nat.sub_ne_zero_of_lt Fintype.one_lt_card) ?_
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one]

omit [Finite k] [ValuativeExtension (LaurentSeries k) F] in
/-- The constants of `k₀` are integral. -/
theorem valuation_laurentConstMap_le_one (a : k₀) :
    valuation F (laurentConstMap k₀ k F a) ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_le
  · exact (valuation_laurentConstMap ha).le

omit [Algebra k₀ k] in
/-- When `F = k((t))[π]`, an element of valuation `< 1` has valuation at most `v(π)`. -/
theorem valuation_le_of_lt_one (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) {y : F}
    (hy : valuation F y < 1) : valuation F y ≤ valuation F x⁻¹ := by
  by_cases hy0 : y = 0
  · rw [hy0, map_zero]
    exact zero_le
  have hγ0 := valuation_inv_root_pos hc hx
  have hγ1 := valuation_inv_root_lt_one hc hx
  obtain ⟨a, rfl⟩ := exists_eq_sum_inv_root_pow hc hx hgen y
  obtain ⟨m, hm⟩ := exists_valuation_sum_eq_zpow hγ0 hγ1
    (fun b hb => valuation_algebraMap_eq_inv_root_zpow hc hx hb) rfl a hy0
  rw [hm] at hy ⊢
  rw [zpow_lt_one_iff_right_of_lt_one₀ hγ0 hγ1] at hy
  calc valuation F x⁻¹ ^ m ≤ valuation F x⁻¹ ^ (1 : ℤ) :=
        (zpow_le_zpow_iff_right_of_lt_one₀ hγ0 hγ1).mpr (by omega)
    _ = valuation F x⁻¹ := zpow_one _

/-- `σπ` has the valuation of `π`. -/
theorem valuation_algEquiv_inv_root (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    {σ : F ≃ₐ[LaurentSeries k] F} {a : k₀} (ha : σ x = x + laurentConstMap k₀ k F a) :
    valuation F (σ x⁻¹) = valuation F x⁻¹ := by
  rw [map_inv₀ σ, ha, map_inv₀, map_inv₀, (valuation F).map_add_eq_of_lt_left]
  exact (valuation_laurentConstMap_le_one a).trans_lt (one_lt_valuation_root hc hx)

omit [Finite k] [ValuativeRel F] [ValuativeExtension (LaurentSeries k) F] in
/-- If `σ x = x + a`, then `σπ − π = −a π σ(π)`. -/
theorem algEquiv_inv_root_sub (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    {σ : F ≃ₐ[LaurentSeries k] F} {a : k₀} (ha : σ x = x + laurentConstMap k₀ k F a) :
    σ x⁻¹ - x⁻¹ = -(laurentConstMap k₀ k F a * x⁻¹ * σ x⁻¹) := by
  have hx0 := root_ne_zero hc hx
  have hσ0 : σ x ≠ 0 := (_root_.map_ne_zero σ).mpr hx0
  rw [map_inv₀ σ]
  rw [ha] at hσ0 ⊢
  field_simp
  ring

/-- `v(σπ − π) = v(a_σ) v(π)²`. -/
theorem valuation_algEquiv_inv_root_sub (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    {σ : F ≃ₐ[LaurentSeries k] F} {a : k₀} (ha : σ x = x + laurentConstMap k₀ k F a) :
    valuation F (σ x⁻¹ - x⁻¹) = valuation F (laurentConstMap k₀ k F a) * valuation F x⁻¹ ^ 2 := by
  rw [algEquiv_inv_root_sub hc hx ha, Valuation.map_neg, map_mul, map_mul,
    valuation_algEquiv_inv_root hc hx ha, sq, mul_assoc]

/-- On integral elements, `σ − 1` moves by at most `v(σπ − π)`. -/
theorem valuation_algEquiv_sub_le (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y)
    {σ : F ≃ₐ[LaurentSeries k] F} {a : k₀} (ha : σ x = x + laurentConstMap k₀ k F a) {y : F}
    (hy : valuation F y ≤ 1) : valuation F (σ y - y) ≤ valuation F (σ x⁻¹ - x⁻¹) := by
  have hγ0 := valuation_inv_root_pos hc hx
  have hγ1 := valuation_inv_root_lt_one hc hx
  have hσπ := valuation_algEquiv_inv_root hc hx ha
  obtain ⟨b, rfl⟩ := exists_eq_sum_inv_root_pow hc hx hgen y
  have hb : ∀ i < Nat.card k₀, valuation F (algebraMap (LaurentSeries k) F (b i)) ≤ 1 :=
    fun i hi => valuation_coeff_le_one hγ0 hγ1
      (fun b hb => valuation_algebraMap_eq_inv_root_zpow hc hx hb) rfl b hy hi
  have key : ∀ i : ℕ, valuation F (σ x⁻¹ ^ i - x⁻¹ ^ i) ≤ valuation F (σ x⁻¹ - x⁻¹) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h : σ x⁻¹ ^ (i + 1) - x⁻¹ ^ (i + 1) =
          σ x⁻¹ ^ i * (σ x⁻¹ - x⁻¹) + (σ x⁻¹ ^ i - x⁻¹ ^ i) * x⁻¹ := by ring
      rw [h]
      refine (valuation F).map_add_le ?_ ?_
      · rw [map_mul, map_pow, hσπ]
        exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hγ1.le)
      · rw [map_mul]
        exact mul_le_of_le_of_le_one ih hγ1.le
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine (valuation F).map_sum_le fun i hi => ?_
  rw [map_mul, map_pow, σ.commutes, ← mul_sub, map_mul]
  calc valuation F (algebraMap (LaurentSeries k) F (b i)) *
        valuation F (σ x⁻¹ ^ i - x⁻¹ ^ i) ≤ 1 * valuation F (σ x⁻¹ - x⁻¹) :=
        mul_le_mul' (hb i (Finset.mem_range.mp hi)) (key i)
    _ = valuation F (σ x⁻¹ - x⁻¹) := one_mul _

end Root

section Lower

open Langlands.Ramification.Local

attribute [local instance] LocalField.Laurent.valuativeRel

variable {k₀ : Type*} [Field k₀] [Finite k₀] {k : Type*} [Field k] [Finite k] [Algebra k₀ k]
  {F : Type*} [Field F] [Algebra (LaurentSeries k) F] {c : k} {x : F}

section Ideal

variable [ValuativeRel F] [ValuativeExtension (LaurentSeries k) F]

omit [Algebra k₀ k] in
/-- An integral element of valuation at most `v(π)^n`, `π = x⁻¹`, lies in `𝔪^n`. -/
theorem mem_maximalIdeal_pow_of_le (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (n : ℕ) (y : (valuation F).integer) (hy : valuation F (y : F) ≤ valuation F x⁻¹ ^ n) :
    y ∈ maximalIdeal (valuation F).integer ^ n := by
  have hx0 := root_ne_zero hc hx
  have hπ : x⁻¹ ∈ (valuation F).integer := (valuation_inv_root_lt_one hc hx).le
  have hz : (y : F) * x ^ n ∈ (valuation F).integer := by
    change valuation F ((y : F) * x ^ n) ≤ 1
    rw [map_mul, map_pow]
    calc valuation F (y : F) * valuation F x ^ n ≤ valuation F x⁻¹ ^ n * valuation F x ^ n :=
          mul_le_mul_left hy _
      _ = 1 := by rw [← mul_pow, ← map_mul, inv_mul_cancel₀ hx0, map_one, one_pow]
  have hyeq : y = (⟨x⁻¹, hπ⟩ : (valuation F).integer) ^ n * ⟨_, hz⟩ := by
    ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
    rw [← mul_assoc, mul_comm _ (y : F), mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow,
      mul_one]
  have hπm : (⟨x⁻¹, hπ⟩ : (valuation F).integer) ∈ maximalIdeal (valuation F).integer := by
    rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact valuation_inv_root_lt_one hc hx
  rw [hyeq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπm n)

omit [Algebra k₀ k] in
/-- When `F = k((t))[π]`, every element of `𝔪^n` has valuation at most `v(π)^n`. -/
theorem valuation_le_of_mem_maximalIdeal_pow (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) {n : ℕ}
    {y : (valuation F).integer} (hy : y ∈ maximalIdeal (valuation F).integer ^ n) :
    valuation F (y : F) ≤ valuation F x⁻¹ ^ n := by
  have hx0 := root_ne_zero hc hx
  have hπ : x⁻¹ ∈ (valuation F).integer := (valuation_inv_root_lt_one hc hx).le
  have hm : maximalIdeal (valuation F).integer ≤
      Ideal.span {(⟨x⁻¹, hπ⟩ : (valuation F).integer)} := by
    intro z hz
    rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      at hz
    have hle := valuation_le_of_lt_one hc hx hgen hz
    have hw : (z : F) * x ∈ (valuation F).integer := by
      change valuation F ((z : F) * x) ≤ 1
      rw [map_mul]
      calc valuation F (z : F) * valuation F x ≤ valuation F x⁻¹ * valuation F x :=
            mul_le_mul_left hle _
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨_, hw⟩, ?_⟩
    ext
    simp only [Subring.coe_mul]
    rw [mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  have hy' := Ideal.pow_right_mono hm n hy
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy'
  obtain ⟨b, hb⟩ := hy'
  rw [← hb, Subring.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
  exact mul_le_of_le_one_left' b.2

end Ideal

variable (T : LocalField.TopologicalData (LaurentSeries k) F)

omit [Field k₀] [Finite k₀] [Finite k] [Algebra k₀ k] in
/-- The action of `σ` on the integers is the restriction of `σ`. -/
theorem integerAutomorphism_coe (σ : F ≃ₐ[LaurentSeries k] F) (y : T.Integers) :
    (integerAutomorphism T (LaurentSeries k) σ y : F) = σ y := rfl

/-- Every `k((t))`-automorphism of `F = k((t))(u)`, `u^q − u = c/t`, lies in `G_1`. -/
theorem lowerRamificationGroup_one_eq_top (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) :
    lowerRamificationGroup T (LaurentSeries k) 1 = ⊤ := by
  let := T.valuativeRel
  have := T.valuativeExtension
  rw [eq_top_iff]
  intro σ _
  rw [mem_lowerRamificationGroup]
  intro y
  obtain ⟨a, ha⟩ := exists_algEquiv_root_eq_add hx σ
  refine mem_maximalIdeal_pow_of_le hc hx (1 + 1) _ ?_
  have hy : valuation F (y : F) ≤ 1 := y.2
  change valuation F (σ y - y) ≤ _
  calc valuation F (σ y - y) ≤ valuation F (σ x⁻¹ - x⁻¹) :=
        valuation_algEquiv_sub_le hc hx hgen ha hy
    _ = valuation F (laurentConstMap k₀ k F a) * valuation F x⁻¹ ^ 2 :=
        valuation_algEquiv_inv_root_sub hc hx ha
    _ ≤ valuation F x⁻¹ ^ (1 + 1) :=
        mul_le_of_le_one_left' (valuation_laurentConstMap_le_one a)

/-- No nontrivial automorphism of `F = k((t))(u)`, `u^q − u = c/t`, lies in `G_2`. -/
theorem lowerRamificationGroup_two_eq_bot (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) :
    lowerRamificationGroup T (LaurentSeries k) 2 = ⊥ := by
  let := T.valuativeRel
  have := T.valuativeExtension
  rw [eq_bot_iff]
  intro σ hσ
  rw [mem_lowerRamificationGroup] at hσ
  rw [Subgroup.mem_bot]
  obtain ⟨a, ha⟩ := exists_algEquiv_root_eq_add hx σ
  have hπ : x⁻¹ ∈ (valuation F).integer := (valuation_inv_root_lt_one hc hx).le
  by_cases ha0 : a = 0
  · have hσx : σ x = x := by rw [ha, ha0, map_zero, add_zero]
    have hσπ : σ x⁻¹ = x⁻¹ := by rw [map_inv₀, hσx]
    ext y
    obtain ⟨p, rfl⟩ := hgen y
    rw [AlgEquiv.one_apply, ← Polynomial.aeval_algHom_apply]
    exact congrArg (fun z => aeval z p) hσπ
  · exfalso
    have hmem := valuation_le_of_mem_maximalIdeal_pow hc hx hgen (hσ ⟨x⁻¹, hπ⟩)
    change valuation F (σ x⁻¹ - x⁻¹) ≤ _ at hmem
    rw [valuation_algEquiv_inv_root_sub hc hx ha, valuation_laurentConstMap ha0, one_mul] at hmem
    have hγ0 := valuation_inv_root_pos hc hx
    have hγ1 := valuation_inv_root_lt_one hc hx
    exact absurd hmem (pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 (by norm_num : 2 < 2 + 1)).not_ge

variable [FiniteDimensional (LaurentSeries k) F]

/-- Herbrand's function of `F = k((t))(u)` takes the value `1` at `1`. -/
theorem herbrandPhi_one_eq_one (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) :
    herbrandPhi T (LaurentSeries k) 1 = 1 := by
  have h1 := lowerRamificationGroup_one_eq_top T hc hx hgen
  have h0 : lowerRamificationGroup T (LaurentSeries k) 0 = ⊤ :=
    top_le_iff.mp (h1 ▸ lowerRamificationGroup_antitone T (LaurentSeries k) zero_le_one)
  have hpos : (0 : ℝ) < lowerGroupOrder T (LaurentSeries k) 0 := by
    exact_mod_cast lowerGroupOrder_pos T (LaurentSeries k) 0
  rw [herbrandPhi_floor T (LaurentSeries k) zero_le_one, Nat.floor_one, Finset.sum_range_one]
  simp only [Nat.cast_one, sub_self, zero_mul, add_zero, zero_add]
  have : lowerGroupOrder T (LaurentSeries k) 1 = lowerGroupOrder T (LaurentSeries k) 0 := by
    unfold lowerGroupOrder
    rw [h1, h0]
  rw [this]
  exact div_self hpos.ne'

/-- The upper group `G^1` of `F = k((t))(u)` is the whole Galois group. -/
theorem upperRamificationGroup_one_eq_top (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) :
    upperRamificationGroup T (LaurentSeries k) 1 = ⊤ := by
  rw [← herbrandPhi_one_eq_one T hc hx hgen, upperRamificationGroup_phi, ← Nat.cast_one,
    lowerRamificationGroupReal_nat]
  exact lowerRamificationGroup_one_eq_top T hc hx hgen

/-- The upper groups `G^v`, `v > 1`, of `F = k((t))(u)` are trivial. -/
theorem upperRamificationGroup_eq_bot_of_one_lt (hc : c ≠ 0)
    (hx : x ^ Nat.card k₀ - x = algebraMap (LaurentSeries k) F (HahnSeries.single (-1) c))
    (hgen : ∀ y : F, ∃ p : (LaurentSeries k)[X], aeval x⁻¹ p = y) {v : ℝ} (hv : 1 < v) :
    upperRamificationGroup T (LaurentSeries k) v = ⊥ := by
  have hψ : 1 < herbrandPsi T (LaurentSeries k) v := by
    have := herbrandPsi_strictMono T (LaurentSeries k) hv
    rwa [← herbrandPhi_one_eq_one T hc hx hgen, herbrandPsi_herbrandPhi] at this
  have hceil : (2 : ℤ) ≤ ⌈herbrandPsi T (LaurentSeries k) v⌉ := by
    have : (1 : ℤ) < ⌈herbrandPsi T (LaurentSeries k) v⌉ := Int.lt_ceil.mpr (by exact_mod_cast hψ)
    omega
  rw [eq_bot_iff, upperRamificationGroup_eq_lower]
  refine (lowerRamificationGroupInt_antitone T (LaurentSeries k) hceil).trans ?_
  have h2 : lowerRamificationGroupInt T (LaurentSeries k) 2 =
      lowerRamificationGroup T (LaurentSeries k) 2 := by
    rw [← lowerRamificationGroupReal_int, ← lowerRamificationGroupReal_nat]
    norm_num
  rw [h2, lowerRamificationGroup_two_eq_bot T hc hx hgen]

end Lower

end Langlands.Henniart.Laumon
