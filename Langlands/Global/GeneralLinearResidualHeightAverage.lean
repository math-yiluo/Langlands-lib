import Langlands.Analysis.HeightShiftCharacters
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Finite height averages approaching an exponential divided difference -/
noncomputable section
open Filter Langlands.Analysis
open scoped Topology Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual

/-- Normalized exponential sum at the left endpoints of the equal subdivisions
of the unit interval. For zero subdivisions it is defined to be zero. -/
def heightAverage (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i ∈ Finset.range n, Complex.exp (z / n) ^ i

theorem heightAverage_le (n : ℕ) (z : ℂ) : ‖heightAverage n z‖ ≤ Real.exp (max z.re 0) := by
  by_cases hn : n = 0
  · simp [heightAverage, hn, (Real.exp_pos _).le]
  have hn' : (0 : ℝ) < n := by positivity
  rw [heightAverage, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, Real.exp (max z.re 0) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hr : (z / (n : ℂ)).re = z.re / n := by
        simp
      have h : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hi).le
      rw [hr, ← mul_div_assoc, div_le_iff₀ hn', mul_comm (max _ _)]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg i)).trans
        (mul_le_mul_of_nonneg_right h (le_max_right _ _))
    _ = _ := by simp [hn]

private theorem exp_dslope_eq (z : ℂ) : z * dslope Complex.exp 0 z = Complex.exp z - 1 := by
  simpa [smul_eq_mul] using sub_smul_dslope Complex.exp 0 z

theorem heightAverage_dslope {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    heightAverage n z * dslope Complex.exp 0 (z / n) = dslope Complex.exp 0 z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  by_cases hz : z = 0
  · simp [heightAverage, hz, hn]
  apply mul_left_cancel₀ hz
  rw [exp_dslope_eq, heightAverage,
    show z * ((n : ℂ)⁻¹ * (∑ i ∈ Finset.range n, Complex.exp (z / n) ^ i) *
        dslope Complex.exp 0 (z / n)) = (∑ i ∈ Finset.range n, Complex.exp (z / n) ^ i) *
        (z / n * dslope Complex.exp 0 (z / n)) by ring,
    exp_dslope_eq, geom_sum_mul, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn']

theorem tendsto_heightAverage (z : ℂ) :
    Tendsto (fun n : ℕ => heightAverage n z) atTop (𝓝 (dslope Complex.exp 0 z)) := by
  have hz : Tendsto (fun n : ℕ => z / n) atTop (𝓝 (0 : ℂ)) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul z
  have hh : Tendsto (fun n : ℕ => dslope Complex.exp 0 (z / n)) atTop (𝓝 (1 : ℂ)) := by
    simpa [Function.comp_def] using
      (continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp 0).differentiableAt).tendsto.comp hz
  have h := (tendsto_const_nhds (x := dslope Complex.exp 0 z)).div hh one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hh.eventually_ne one_ne_zero] with n hn hne
  exact (div_eq_iff hne).mpr (heightAverage_dslope hn.ne' z).symm

theorem exp_dslope_bound (z : ℂ) :
    (1 + ‖z‖) * ‖dslope Complex.exp 0 z‖ ≤ 3 * Real.exp (max z.re 0) := by
  have h : ‖dslope Complex.exp 0 z‖ ≤ Real.exp (max z.re 0) :=
    le_of_tendsto (tendsto_heightAverage z).norm (Eventually.of_forall fun n => heightAverage_le n z)
  rw [add_mul, one_mul, ← norm_mul, exp_dslope_eq]
  have h₁ := (norm_sub_le (Complex.exp z) 1)
  rw [Complex.norm_exp, norm_one] at h₁
  linarith [Real.exp_le_exp.mpr (le_max_left z.re 0), Real.exp_le_exp.mpr (le_max_right z.re 0),
    Real.exp_zero]

variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

theorem heightAverage_mem (n : ℕ) (a : ℂ) (y : Y) :
    (fun z : Z => heightAverage n (a + ∑ i, z i * y i)) ∈ heightShiftAlgebra b := by
  let h : Z → ℂ := fun z => Complex.exp ((a + ∑ i, z i * y i) / n)
  have he : h = Complex.exp (a / n) • heightShiftCharacter (-((n : ℝ)⁻¹ • y)) := by
    funext z
    simp only [h, Pi.smul_apply, smul_eq_mul, heightShiftCharacter, Pi.neg_apply,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      mul_neg, Finset.sum_neg_distrib, neg_neg, ← Complex.exp_add, add_div]
    congr 2
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hh : h ∈ heightShiftAlgebra b := he ▸ (heightShiftAlgebra b).smul_mem (heightShiftCharacter_mem _) _
  have hm : (∑ i ∈ Finset.range n, h ^ i) ∈ heightShiftAlgebra b :=
    (heightShiftAlgebra b).sum_mem (fun i _ => pow_mem hh i)
  convert (heightShiftAlgebra b).smul_mem hm (n : ℂ)⁻¹ using 1
  funext z
  simp only [heightAverage, h, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.pow_apply]

end Langlands.Global.GeneralLinearResidual
