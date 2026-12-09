import Langlands.Analysis.ConvergentPowerSeries.Order

/-!
# Evaluating convergent power series

`eval F z = ∑ d, a_d z^d` is the value of the power series `F = ∑ a_d X^d` at a point
`z : σ → ℂ`. On a closed polydisc `|z i| ≤ r i` where `pnorm r F` is finite the series converges
absolutely, and there evaluation is additive and multiplicative, sends constants to themselves
and the variables to the coordinates. Polynomials evaluate everywhere to their usual values.
-/

open scoped ENNReal NNReal
open MvPowerSeries Finset

namespace Langlands.Analysis.ConvergentPowerSeries

variable {σ : Type*} [Fintype σ]

/-- The value `z^d = ∏ i, z i ^ d i` of the monomial with exponent `d` at the point `z`. -/
noncomputable def monomialValue (z : σ → ℂ) (d : σ →₀ ℕ) : ℂ := ∏ i, z i ^ d i

theorem nnnorm_monomialValue (z : σ → ℂ) (d : σ →₀ ℕ) :
    ‖monomialValue z d‖₊ = monoWeight (fun i => ‖z i‖₊) d := by
  simp [monomialValue, monoWeight, nnnorm_prod, nnnorm_pow]

theorem monomialValue_add (z : σ → ℂ) (a b : σ →₀ ℕ) :
    monomialValue z (a + b) = monomialValue z a * monomialValue z b := by
  simp [monomialValue, pow_add, Finset.prod_mul_distrib]

@[simp]
theorem monomialValue_zero (z : σ → ℂ) : monomialValue z 0 = 1 := by
  simp [monomialValue]

theorem monomialValue_single [DecidableEq σ] (z : σ → ℂ) (i : σ) (k : ℕ) :
    monomialValue z (Finsupp.single i k) = z i ^ k := by
  unfold monomialValue
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj]) (by simp)]
  simp

/-- The value at `z` of a formal power series: the sum of its terms `a_d z^d`. -/
noncomputable def eval (F : MvPowerSeries σ ℂ) (z : σ → ℂ) : ℂ :=
  ∑' d, coeff d F * monomialValue z d

/-- The closed polydisc `|z i| ≤ r i`. -/
def polydisc (r : σ → ℝ≥0) : Set (σ → ℂ) := {z | ∀ i, ‖z i‖₊ ≤ r i}

theorem summable_nnnorm_term {r : σ → ℝ≥0} {F : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    {z : σ → ℂ} (hz : z ∈ polydisc r) :
    Summable fun d => ‖coeff d F * monomialValue z d‖₊ := by
  have h1 : Summable fun d => ‖coeff d F‖₊ * monoWeight r d :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hF
  refine NNReal.summable_of_le (fun d => ?_) h1
  rw [nnnorm_mul, nnnorm_monomialValue]
  exact mul_le_mul_of_nonneg_left (monoWeight_mono (fun i => hz i) d) zero_le

theorem summable_norm_term {r : σ → ℝ≥0} {F : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    {z : σ → ℂ} (hz : z ∈ polydisc r) :
    Summable fun d => ‖coeff d F * monomialValue z d‖ :=
  NNReal.summable_coe.mpr (summable_nnnorm_term hF hz)

theorem summable_term {r : σ → ℝ≥0} {F : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    {z : σ → ℂ} (hz : z ∈ polydisc r) :
    Summable fun d => coeff d F * monomialValue z d :=
  (summable_norm_term hF hz).of_norm

theorem hasSum_eval {r : σ → ℝ≥0} {F : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    {z : σ → ℂ} (hz : z ∈ polydisc r) :
    HasSum (fun d => coeff d F * monomialValue z d) (eval F z) :=
  (summable_term hF hz).hasSum

theorem norm_eval_le {r : σ → ℝ≥0} {F : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    {z : σ → ℂ} (hz : z ∈ polydisc r) : (‖eval F z‖₊ : ℝ≥0∞) ≤ pnorm r F := by
  calc (‖eval F z‖₊ : ℝ≥0∞) ≤ ((∑' d, ‖coeff d F * monomialValue z d‖₊ : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast nnnorm_tsum_le (summable_nnnorm_term hF hz)
    _ = ∑' d, ((‖coeff d F * monomialValue z d‖₊ : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_tsum (summable_nnnorm_term hF hz)
    _ ≤ pnorm r F := by
        refine ENNReal.tsum_le_tsum fun d => ?_
        rw [ENNReal.coe_le_coe, nnnorm_mul, nnnorm_monomialValue]
        exact mul_le_mul_of_nonneg_left (monoWeight_mono (fun i => hz i) d) zero_le

theorem eval_add {r : σ → ℝ≥0} {F G : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    (hG : pnorm r G ≠ ⊤) {z : σ → ℂ} (hz : z ∈ polydisc r) :
    eval (F + G) z = eval F z + eval G z := by
  unfold eval
  rw [← (summable_term hF hz).tsum_add (summable_term hG hz)]
  simp [add_mul]

theorem eval_neg (F : MvPowerSeries σ ℂ) (z : σ → ℂ) : eval (-F) z = -eval F z := by
  unfold eval
  rw [← tsum_neg]
  simp

theorem eval_sub {r : σ → ℝ≥0} {F G : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    (hG : pnorm r G ≠ ⊤) {z : σ → ℂ} (hz : z ∈ polydisc r) :
    eval (F - G) z = eval F z - eval G z := by
  rw [sub_eq_add_neg, eval_add hF (by rwa [pnorm_neg]) hz, eval_neg, sub_eq_add_neg]

theorem eval_mul {r : σ → ℝ≥0} {F G : MvPowerSeries σ ℂ} (hF : pnorm r F ≠ ⊤)
    (hG : pnorm r G ≠ ⊤) {z : σ → ℂ} (hz : z ∈ polydisc r) :
    eval (F * G) z = eval F z * eval G z := by
  classical
  unfold eval
  have hFG : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) =>
      (coeff x.1 F * monomialValue z x.1) * (coeff x.2 G * monomialValue z x.2) :=
    summable_mul_of_summable_norm (f := fun d => coeff d F * monomialValue z d)
      (g := fun d => coeff d G * monomialValue z d) (summable_norm_term hF hz)
      (summable_norm_term hG hz)
  rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_term hF hz) (summable_term hG hz)
    hFG]
  refine tsum_congr fun d => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, monomialValue_add]
  ring

theorem eval_C (c : ℂ) (z : σ → ℂ) : eval (C c : MvPowerSeries σ ℂ) z = c := by
  classical
  unfold eval
  rw [tsum_eq_single 0 (fun d hd => by rw [coeff_C]; simp [hd])]
  rw [coeff_C]
  simp

theorem eval_X [DecidableEq σ] (i : σ) (z : σ → ℂ) : eval (X i : MvPowerSeries σ ℂ) z = z i := by
  unfold eval
  rw [tsum_eq_single (Finsupp.single i 1) (fun d hd => by simp [coeff_X, hd])]
  simp [coeff_X, monomialValue_single]

theorem eval_coe (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    eval (p : MvPowerSeries σ ℂ) z = MvPolynomial.eval z p := by
  unfold eval
  rw [tsum_eq_sum (s := p.support) (fun d hd => by
    simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hd]), MvPolynomial.eval_eq]
  simp only [MvPolynomial.coeff_coe, monomialValue]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    simp [Finsupp.notMem_support_iff.mp hi]).symm

theorem pnorm_coe_ne_top (r : σ → ℝ≥0) (p : MvPolynomial σ ℂ) :
    pnorm r (p : MvPowerSeries σ ℂ) ≠ ⊤ := by
  unfold pnorm
  rw [tsum_eq_sum (s := p.support) (fun d hd => by
    simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hd])]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top

end Langlands.Analysis.ConvergentPowerSeries
