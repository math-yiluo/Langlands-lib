import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Mellin coordinates for the complex rank-one radial integral -/

open MeasureTheory Set

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The reciprocal of the norm of the bottom row `[1,z]` at radius `r`. -/
def radialParameter (r : ℝ) : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹

theorem radialParameter_pos (r : ℝ) : 0 < radialParameter r := by
  unfold radialParameter
  positivity

theorem radialParameter_sq (r : ℝ) : radialParameter r ^ 2 = (1 + r ^ 2)⁻¹ := by
  rw [radialParameter, inv_pow, Real.sq_sqrt (by positivity)]

private theorem radialParameter_lt_one {r : ℝ} (hr : 0 < r) : radialParameter r < 1 := by
  apply inv_lt_one_of_one_lt₀
  have hs : 1 < 1 + r ^ 2 := by nlinarith [sq_pos_of_pos hr]
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (x := 1) (by norm_num) hs

private theorem radialParameter_injOn : InjOn radialParameter (Ioi 0) := by
  apply StrictAntiOn.injOn
  intro x hx y _ hxy
  change (Real.sqrt (1 + y ^ 2))⁻¹ < (Real.sqrt (1 + x ^ 2))⁻¹
  have hx₀ : 0 < x := hx
  have hs : x ^ 2 < y ^ 2 := (sq_lt_sq₀ hx₀.le (hx₀.trans hxy).le).2 hxy
  apply strictAntiOn_inv_pos (show 0 < Real.sqrt (1 + x ^ 2) by positivity)
    (show 0 < Real.sqrt (1 + y ^ 2) by positivity)
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

private theorem radialParameter_image : radialParameter '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨radialParameter_pos r, radialParameter_lt_one hr⟩
  · intro ht
    have ht' : 1 < t⁻¹ := (one_lt_inv₀ ht.1).2 ht.2
    have hsq : 1 < t⁻¹ ^ 2 := by
      simpa only [one_pow] using (sq_lt_sq₀ zero_le_one (zero_le_one.trans ht'.le)).2 ht'
    let r := Real.sqrt (t⁻¹ ^ 2 - 1)
    have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.2 hsq)
    have he : 1 + r ^ 2 = t⁻¹ ^ 2 := by
      dsimp only [r]
      rw [Real.sq_sqrt (sub_nonneg.2 hsq.le)]
      ring
    exact ⟨r, hr, by rw [radialParameter, he, Real.sqrt_sq (inv_nonneg.2 ht.1.le), inv_inv]⟩

private theorem hasDerivAt_radialParameter (r : ℝ) :
    HasDerivAt radialParameter (-(r * radialParameter r ^ 3)) r := by
  have hy : 0 < 1 + r ^ 2 := by positivity
  have hr : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 hy
  have h := ((((hasDerivAt_id r).pow 2).const_add (1 : ℝ)).sqrt hy.ne').inv hr.ne'
  have he : -(2 * r / (2 * Real.sqrt (1 + r ^ 2))) / Real.sqrt (1 + r ^ 2) ^ 2 =
      -(r * radialParameter r ^ 3) := by
    rw [radialParameter, inv_pow]
    field_simp [hr.ne']
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  rw [← he]
  exact h

private theorem radial_power (u : ℂ) (r : ℝ) :
    (radialParameter r : ℂ) ^ (2 * u - 1) * (radialParameter r : ℂ) ^ (3 : ℕ) =
      ((1 + r ^ 2 : ℝ) : ℂ) ^ (-u - 1) := by
  have ht := radialParameter_pos r
  have htC := Complex.ofReal_ne_zero.mpr ht.ne'
  have hy : 0 < 1 + r ^ 2 := by positivity
  have hyC := Complex.ofReal_ne_zero.mpr hy.ne'
  have hlog : Real.log (radialParameter r) = -(Real.log (1 + r ^ 2) / 2) := by
    rw [radialParameter, Real.log_inv, Real.log_sqrt hy.le]
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ htC,
    Complex.cpow_def_of_ne_zero htC, Complex.cpow_def_of_ne_zero hyC,
    ← Complex.ofReal_log ht.le, ← Complex.ofReal_log hy.le, hlog]
  congr 1
  push_cast
  ring

/-- Under `t = 1 / √(1+r²)`, the complex rank-one radial density becomes `t^(2u-1) dt`. -/
theorem radialIntegral_eq_mellin (F : ℝ → E) (u : ℂ) :
    (∫ r in Ioi (0 : ℝ), r • (((1 + r ^ 2 : ℝ) : ℂ) ^ (-u - 1) • F (radialParameter r))) =
      mellin ((Ioc 0 1).indicator F) (2 * u) := by
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ => (hasDerivAt_radialParameter r).hasDerivWithinAt) radialParameter_injOn
    (fun t => (t : ℂ) ^ (2 * u - 1) • F t)
  rw [radialParameter_image] at he
  have hm : mellin ((Ioc 0 1).indicator F) (2 * u) =
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (2 * u - 1) • F t := by
    simp_rw [mellin, ← Set.indicator_smul, MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, integral_Ioc_eq_integral_Ioo]
  rw [hm, he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  have hj : 0 ≤ r * radialParameter r ^ 3 := mul_nonneg hr.le (pow_nonneg (radialParameter_pos r).le _)
  rw [abs_neg, abs_of_nonneg hj, ← Complex.coe_smul r, ← Complex.coe_smul (r * radialParameter r ^ 3),
    ← mul_smul, ← mul_smul]
  push_cast
  rw [mul_assoc, mul_comm ((radialParameter r : ℂ) ^ (3 : ℕ)), radial_power]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
