import Langlands.Analysis.CauchyTailGram
import Langlands.Analysis.TruncationDisplacement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Moving a cutoff on exponential tails -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Real

namespace Langlands.Analysis

variable {I E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Pairings after moving a cutoff by nonnegative amounts. The overlap is
measured from the larger cutoff. -/
def HasExponentialTails (w : ℝ → I → E) (b : I → B) (r : I → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → ∀ i j,
    ⟪w a i, w c j⟫_ℂ = ∫ t in Ioi (max a c),
      Real.exp (-(r i + r j) * t) • ⟪b i, b j⟫_ℂ

namespace HasExponentialTails

variable {w : ℝ → I → E} {b : I → B} {r : I → ℝ} (h : HasExponentialTails w b r)
include h

/-- Integration on the full half-line gives the Cauchy Gram relation. -/
theorem cauchyTail : HasCauchyTail (w 0) b r := by
  refine ⟨h.1, fun i j => ?_⟩
  have hr := add_pos (h.1 i) (h.1 j)
  rw [h.2 0 le_rfl 0 le_rfl, max_self, integral_smul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hr), mul_zero, Real.exp_zero, neg_div_neg_eq,
    Complex.real_smul, ← Complex.ofReal_add, ← mul_assoc, ← Complex.ofReal_mul,
    mul_one_div_cancel hr.ne', Complex.ofReal_one, one_mul]

private theorem strip_pairing {a : ℝ} (ha : 0 ≤ a) (i j : I) :
    ⟪w 0 i - w a i, w 0 j - w a j⟫_ℂ = ∫ t in (0 : ℝ)..a,
      ⟪Real.exp (-r i * t) • b i, Real.exp (-r j * t) • b j⟫_ℂ := by
  have hint : IntegrableOn (fun t => Real.exp (-(r i + r j) * t) • ⟪b i, b j⟫_ℂ) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (h.1 i) (h.1 j))) 0).smul_const _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h.2 0 le_rfl 0 le_rfl,
    h.2 0 le_rfl a ha, h.2 a ha 0 le_rfl, h.2 a ha a ha, max_self, max_eq_right ha,
    max_eq_left ha, max_self, sub_self, sub_zero, intervalIntegral.integral_Ioi_sub_Ioi hint ha]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul, ← Real.exp_add,
    neg_add, add_mul]

variable [Fintype I]
local notation "L" => Fintype.linearCombination ℂ

/-- The squared norm removed by shifting the cutoff is the integral of the
squared boundary profile over the intervening strip. -/
theorem strip_norm_sq (x : I → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ‖L (w 0) x - L (w a) x‖ ^ 2 =
      ∫ t in (0 : ℝ)..a, ‖L (fun i => Real.exp (-r i * t) • b i) x‖ ^ 2 := by
  let f (i : I) (t : ℝ) := x i • Real.exp (-r i * t) • b i
  have hf (i : I) : Continuous (f i) := by unfold f; fun_prop
  have hg (j : I) : Continuous (fun t => ∑ i, ⟪f i t, f j t⟫_ℂ) := by
    exact continuous_finsetSum _ fun i _ => (hf i).inner (hf j)
  have he : L (w 0) x - L (w a) x = ∑ i, x i • (w 0 i - w a i) := by
    simp only [Fintype.linearCombination_apply, smul_sub, Finset.sum_sub_distrib]
  have heq : ⟪L (w 0) x - L (w a) x, L (w 0) x - L (w a) x⟫_ℂ =
      ∫ t in (0 : ℝ)..a, ⟪∑ i, f i t, ∑ i, f i t⟫_ℂ := by
    rw [he]
    simp only [sum_inner, inner_sum]
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hg j).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum
      (fun i _ => ((hf i).inner (hf j)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, inner_smul_left, inner_smul_right, intervalIntegral.integral_const_mul,
      h.strip_pairing ha]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, intervalIntegral.integral_ofReal, Complex.ofReal_inj] at heq
  exact heq

/-- Cancellation at the original boundary makes the squared error cubic
in the width of the strip. -/
theorem strip_bound (x : I → ℂ) (hx : L b x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → ‖L (w 0) x - L (w a) x‖ ^ 2 ≤ C * a ^ 3 := by
  let C := ∑ i, r i * ‖x i • b i‖
  refine ⟨C ^ 2, sq_nonneg _, fun a ha => ?_⟩
  let f (t : ℝ) := L (fun i => Real.exp (-r i * t) • b i) x
  have hf : Continuous f := by simp only [f, Fintype.linearCombination_apply]; fun_prop
  have hb (t : ℝ) (ht : t ∈ Icc 0 a) : ‖f t‖ ≤ C * a := by
    have he : f t = ∑ i, (Real.exp (-r i * t) - 1) • (x i • b i) := by
      conv_lhs => rw [← sub_zero (f t), ← hx]
      simp only [f, Fintype.linearCombination_apply, sub_smul, one_smul,
        Finset.sum_sub_distrib, smul_comm (x _) (Real.exp _)]
    rw [he]
    apply (norm_sum_le _ _).trans
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.1 i).le) ht.1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1),
      mul_right_comm (r i)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith [Real.add_one_le_exp (-r i * t), mul_le_mul_of_nonneg_left ht.2 (h.1 i).le]
  rw [h.strip_norm_sq x ha]
  calc
    _ ≤ ∫ _t in (0 : ℝ)..a, (C * a) ^ 2 := intervalIntegral.integral_mono_on ha
      ((hf.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Suppose shifting the cutoff by `A * |t|` makes each tail orthogonal to
both the subspace and its time-`t` translate. On zero-boundary combinations
this shift gives the required approximation with error `o(|t|)`. -/
theorem negligibleBoundary {S : Submodule ℂ E} {T : ℝ → E → E}
    (h0 : ∀ i, w 0 i ∈ Sᗮ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, w (A * |t|) i ∈ Sᗮ ∧
      ∀ y ∈ S, ⟪w (A * |t|) i, T t y⟫_ℂ = 0)
    (x : I → ℂ) (hx : L b x = 0) : HasNegligibleBoundary S T (L (w 0) x) := by
  have hm (a : ℝ) (ha : ∀ i, w a i ∈ Sᗮ) : L (w a) x ∈ Sᗮ := by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i)
  refine ⟨hm 0 h0, fun ε hε => ?_⟩
  obtain ⟨C, -, hC⟩ := h.strip_bound x hx
  have ht : Tendsto (fun t : ℝ => C * A ^ 3 * |t|) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => C * A ^ 3 * |t|) 0 by fun_prop).tendsto
  filter_upwards [hs, ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t ht' hlt
  refine ⟨L (w (A * |t|)) x, hm _ fun i => (ht' i).1, ?_, ?_⟩
  · intro y hy
    simp only [Fintype.linearCombination_apply, sum_inner, inner_smul_left,
      fun i => (ht' i).2 y hy, mul_zero, Finset.sum_const_zero]
  · apply le_of_sq_le_sq _ (by positivity)
    refine (hC _ (mul_nonneg hA (abs_nonneg t))).trans ?_
    change C * A ^ 3 * |t| < ε ^ 2 at hlt
    rw [mul_pow ε, show C * (A * |t|) ^ 3 = C * A ^ 3 * |t| * |t| ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)

end HasExponentialTails
end Langlands.Analysis
