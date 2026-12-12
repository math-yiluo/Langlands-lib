import Langlands.MathlibBase

/-!
# Weighted `ℓ¹` norms of multivariate power series over `ℂ`

For a polyradius `r : σ → ℝ≥0` and a formal power series `F = ∑ a_d X^d` over `ℂ` in finitely
many variables, `pnorm r F = ∑ |a_d| r^d ∈ [0, ∞]`. These norms are subadditive and
submultiplicative, monotone in the radii, and shrink linearly when the radii of a set of
variables are rescaled, provided the series has no monomials free of those variables.
-/

open scoped ENNReal NNReal
open MvPowerSeries Finset

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ : Type*} [Fintype σ]

/-- The value `r^d = ∏ i, r i ^ d i` of the monomial with exponent `d` at the polyradius `r`. -/
noncomputable def monoWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ≥0 := ∏ i, r i ^ d i

theorem monoWeight_add (r : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    monoWeight r (a + b) = monoWeight r a * monoWeight r b := by
  simp [monoWeight, pow_add, Finset.prod_mul_distrib]

@[simp]
theorem monoWeight_zero (r : σ → ℝ≥0) : monoWeight r 0 = 1 := by
  simp [monoWeight]

theorem monoWeight_single [DecidableEq σ] (r : σ → ℝ≥0) (i : σ) (k : ℕ) :
    monoWeight r (Finsupp.single i k) = r i ^ k := by
  unfold monoWeight
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
    (by simp)]
  simp

theorem monoWeight_mono {r r' : σ → ℝ≥0} (h : r ≤ r') (d : σ →₀ ℕ) :
    monoWeight r d ≤ monoWeight r' d :=
  Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => pow_le_pow_left₀ zero_le (h i) _

/-- The weighted `ℓ¹` norm `∑ |a_d| r^d` of a power series, with values in `[0, ∞]`. -/
noncomputable def pnorm (r : σ → ℝ≥0) (F : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' d, ((‖coeff d F‖₊ * monoWeight r d : ℝ≥0) : ℝ≥0∞)

theorem coe_nnnorm_coeff_mul_le_pnorm (r : σ → ℝ≥0) (F : MvPowerSeries σ ℂ) (d : σ →₀ ℕ) :
    ((‖coeff d F‖₊ * monoWeight r d : ℝ≥0) : ℝ≥0∞) ≤ pnorm r F :=
  ENNReal.le_tsum (f := fun d => ((‖coeff d F‖₊ * monoWeight r d : ℝ≥0) : ℝ≥0∞)) d

theorem pnorm_add_le (r : σ → ℝ≥0) (F G : MvPowerSeries σ ℂ) :
    pnorm r (F + G) ≤ pnorm r F + pnorm r G := by
  unfold pnorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (nnnorm_add_le _ _) zero_le

@[simp]
theorem pnorm_neg (r : σ → ℝ≥0) (F : MvPowerSeries σ ℂ) : pnorm r (-F) = pnorm r F := by
  simp [pnorm, map_neg]

theorem pnorm_sub_le (r : σ → ℝ≥0) (F G : MvPowerSeries σ ℂ) :
    pnorm r (F - G) ≤ pnorm r F + pnorm r G := by
  simpa [sub_eq_add_neg] using pnorm_add_le r F (-G)

theorem pnorm_smul (r : σ → ℝ≥0) (c : ℂ) (F : MvPowerSeries σ ℂ) :
    pnorm r (c • F) = ‖c‖₊ * pnorm r F := by
  unfold pnorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [coeff_smul, nnnorm_mul, mul_assoc, ENNReal.coe_mul]

@[simp]
theorem pnorm_zero (r : σ → ℝ≥0) : pnorm r (0 : MvPowerSeries σ ℂ) = 0 := by
  simp [pnorm]

theorem pnorm_C (r : σ → ℝ≥0) (c : ℂ) : pnorm r (C c : MvPowerSeries σ ℂ) = ‖c‖₊ := by
  classical
  unfold pnorm
  rw [tsum_eq_single 0 (fun d hd => by simp [coeff_C, hd])]
  simp [coeff_C]

@[simp]
theorem pnorm_one (r : σ → ℝ≥0) : pnorm r (1 : MvPowerSeries σ ℂ) = 1 := by
  simpa using pnorm_C r (1 : ℂ)

theorem pnorm_X [DecidableEq σ] (r : σ → ℝ≥0) (i : σ) :
    pnorm r (X i : MvPowerSeries σ ℂ) = r i := by
  unfold pnorm
  rw [tsum_eq_single (Finsupp.single i 1) (fun d hd => by simp [coeff_X, hd])]
  simp [coeff_X, monoWeight_single]

omit [Fintype σ] in
/-- Cauchy product formula for sums in `[0, ∞]` indexed by exponents. -/
theorem ennreal_tsum_mul_tsum_eq_tsum_sum_antidiagonal [DecidableEq σ] (f g : (σ →₀ ℕ) → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' d, ∑ p ∈ antidiagonal d, f p.1 * g p.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun a b => f a * g b),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun d => ?_
  rw [← Finset.tsum_subtype (antidiagonal d) (fun p => f p.1 * g p.2)]
  rfl

theorem pnorm_mul_le (r : σ → ℝ≥0) (F G : MvPowerSeries σ ℂ) :
    pnorm r (F * G) ≤ pnorm r F * pnorm r G := by
  classical
  unfold pnorm
  rw [ennreal_tsum_mul_tsum_eq_tsum_sum_antidiagonal]
  refine ENNReal.tsum_le_tsum fun d => ?_
  simp_rw [← ENNReal.coe_mul]
  rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe, coeff_mul]
  calc ‖∑ p ∈ antidiagonal d, coeff p.1 F * coeff p.2 G‖₊ * monoWeight r d
      ≤ (∑ p ∈ antidiagonal d, ‖coeff p.1 F‖₊ * ‖coeff p.2 G‖₊) * monoWeight r d := by
        refine mul_le_mul_of_nonneg_right ((nnnorm_sum_le _ _).trans ?_) zero_le
        exact Finset.sum_le_sum fun p _ => nnnorm_mul_le _ _
    _ = ∑ p ∈ antidiagonal d,
          ‖coeff p.1 F‖₊ * monoWeight r p.1 * (‖coeff p.2 G‖₊ * monoWeight r p.2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, monoWeight_add]
        ring

theorem pnorm_pow_le (r : σ → ℝ≥0) (F : MvPowerSeries σ ℂ) (n : ℕ) :
    pnorm r (F ^ n) ≤ pnorm r F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (pnorm_mul_le r _ _).trans (mul_le_mul_left ih _)

theorem pnorm_sum_le {ι : Type*} (r : σ → ℝ≥0) (s : Finset ι) (F : ι → MvPowerSeries σ ℂ) :
    pnorm r (∑ i ∈ s, F i) ≤ ∑ i ∈ s, pnorm r (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pnorm_add_le r _ _).trans (add_le_add le_rfl ih)

theorem pnorm_mono {r r' : σ → ℝ≥0} (h : r ≤ r') (F : MvPowerSeries σ ℂ) :
    pnorm r F ≤ pnorm r' F :=
  ENNReal.tsum_le_tsum fun d => ENNReal.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_left (monoWeight_mono h d) zero_le)

/-- Rescaling: if every monomial of `F` involves a variable of `S`, and the radii `r'` are
at most `t ≤ 1` times `r` on `S` and at most `r` elsewhere, then `pnorm r' F ≤ t * pnorm r F`. -/
theorem pnorm_le_mul_of_coeff_eq_zero [DecidableEq σ] {r r' : σ → ℝ≥0} {t : ℝ≥0} (ht : t ≤ 1)
    (S : Finset σ)
    (hr : ∀ i, r' i ≤ if i ∈ S then t * r i else r i) {F : MvPowerSeries σ ℂ}
    (hF : ∀ d : σ →₀ ℕ, (∀ i ∈ S, d i = 0) → coeff d F = 0) :
    pnorm r' F ≤ t * pnorm r F := by
  unfold pnorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
  by_cases hd : ∀ i ∈ S, d i = 0
  · simp [hF d hd]
  push Not at hd
  obtain ⟨i₀, hi₀S, hi₀⟩ := hd
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  -- `r'^d ≤ ∏ (c_i r_i)^{d_i}` with `c_i = t` on `S` and `1` elsewhere
  let c : σ → ℝ≥0 := fun i => if i ∈ S then t else 1
  have hc1 : ∀ i, c i ≤ 1 := fun i => by
    simp only [c]; split_ifs <;> simp [ht]
  calc monoWeight r' d ≤ ∏ i, (c i * r i) ^ d i := by
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ =>
          pow_le_pow_left₀ zero_le ?_ _
        refine (hr i).trans ?_
        simp only [c]; split_ifs <;> simp
    _ = (∏ i, c i ^ d i) * monoWeight r d := by
        simp [monoWeight, mul_pow, Finset.prod_mul_distrib]
    _ ≤ t * monoWeight r d := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        calc c i₀ ^ d i₀ * ∏ x ∈ Finset.univ.erase i₀, c x ^ d x ≤ t * 1 := by
              refine mul_le_mul ?_ (Finset.prod_le_one₀ (fun _ _ => zero_le)
                fun i _ => pow_le_one₀ zero_le (hc1 i)) zero_le zero_le
              simp only [c, hi₀S, ↓reduceIte]
              exact pow_le_of_le_one zero_le ht hi₀
          _ = t := mul_one t

/-- A power series whose coefficients agree, on monomials of weight `< N`, with those of
`S N`, has norm at most any common bound of the norms of the `S N`. -/
theorem pnorm_le_of_forall_coeff_eq {r : σ → ℝ≥0} {F : MvPowerSeries σ ℂ}
    (wt : (σ →₀ ℕ) → ℕ) (S : ℕ → MvPowerSeries σ ℂ) {C : ℝ≥0∞}
    (hS : ∀ N d, wt d < N → coeff d F = coeff d (S N)) (hC : ∀ N, pnorm r (S N) ≤ C) :
    pnorm r F ≤ C := by
  unfold pnorm
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ d ∈ s, ((‖coeff d F‖₊ * monoWeight r d : ℝ≥0) : ℝ≥0∞)
      = ∑ d ∈ s, ((‖coeff d (S (s.sup wt + 1))‖₊ * monoWeight r d : ℝ≥0) : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hS _ d (Nat.lt_succ_of_le (Finset.le_sup hd))]
    _ ≤ pnorm r (S (s.sup wt + 1)) := ENNReal.sum_le_tsum _
    _ ≤ C := hC _

end Langlands.Analysis.ConvergentPowerSeries
