import Langlands.Representation.NormalizedIntertwining.Archimedean.SmoothRealAngleContinuation

/-! # The real Mellin numerator in the cotangent coordinate -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

open Langlands.Archimedean.RealBlockFourierFinite (expMode)
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.TruncatedMellin (denominator)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The kernel in the real root coordinate, before applying the cotangent Jacobian. -/
def HasCotangentAmplitude (f : ℝ → E) (F : ℝ → E) (u : ℂ) : Prop :=
  ∀ θ ∈ Ioo 0 Real.pi, f (cotan θ) = (Real.sin θ : ℂ) ^ (u + 1) • F θ

private theorem HasCotangentAmplitude.jacobian_eq {f F : ℝ → E} {u : ℂ}
    (h : HasCotangentAmplitude f F u) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    |-(Real.sin θ ^ 2)⁻¹| • f (cotan θ) = angleIntegrand F u θ := by
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hθ).ne'
  have hscale : (((Real.sin θ ^ 2)⁻¹ : ℝ) : ℂ) = (Real.sin θ : ℂ) ^ (-(2 : ℂ)) := by
    rw [Complex.cpow_neg, Complex.cpow_two]
    push_cast
    rfl
  rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), ← Complex.coe_smul,
    h θ hθ, hscale, ← mul_smul, ← Complex.cpow_add _ _ hs, angleIntegrand]
  congr 2
  ring

/-- The cotangent substitution reduces the integral over the real root coordinate
to the weighted angle integral. -/
theorem HasCotangentAmplitude.integral_eq_angleIntegral {f F : ℝ → E} {u : ℂ}
    (h : HasCotangentAmplitude f F u) :
    (∫ x, f x) = ∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ := by
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ hθ => (hasDerivAt_cotan (sin_pos_of_mem_Ioo hθ).ne').hasDerivWithinAt)
    cotan_injOn f
  rw [cotan_image, Measure.restrict_univ] at hj
  exact hj.trans (setIntegral_congr_fun measurableSet_Ioo fun _ hθ => h.jacobian_eq hθ)

/-- A continuous cotangent amplitude gives an integrable root kernel on `Re(u) > 0`. -/
theorem HasCotangentAmplitude.integrable {f F : ℝ → E} {u : ℂ}
    (h : HasCotangentAmplitude f F u) (hF : Continuous F) (hu : 0 < u.re) :
    Integrable f := by
  obtain ⟨_, _, hi⟩ := exists_differentiable_modeIntegral 0
  have hweight : IntegrableOn (fun θ => (Real.sin θ : ℂ) ^ (u - 1)) (Ioo 0 Real.pi) := by
    refine (hi u hu).1.congr_fun (fun θ _ => ?_) measurableSet_Ioo
    simp [modeIntegrand, expMode]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn
    hF.continuousOn
  have hcont : ContinuousOn (angleIntegrand F u) (Ioo 0 Real.pi) :=
    ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.cpow_const
      fun _ hθ => Complex.ofReal_mem_slitPlane.2 (sin_pos_of_mem_Ioo hθ)).smul hF.continuousOn
  have hAngle : IntegrableOn (angleIntegrand F u) (Ioo 0 Real.pi) := by
    refine (hweight.mul_const ((|C| : ℝ) : ℂ)).mono
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ
    rw [angleIntegrand, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left ((hC θ (Ioo_subset_Icc_self hθ)).trans (le_abs_self C))
      (norm_nonneg _)
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ hθ => (hasDerivAt_cotan (sin_pos_of_mem_Ioo hθ).ne').hasDerivWithinAt)
    cotan_injOn f
  rw [cotan_image, integrableOn_univ] at hj
  exact hj.mpr (hAngle.congr_fun (fun _ hθ => (h.jacobian_eq hθ).symm) measurableSet_Ioo)

/-- The angle numerator agrees with the cleared integral in the real root coordinate. -/
theorem HasCotangentAmplitude.numerator_eq_smul_integral [CompleteSpace E] (n : ℕ)
    {f F : ℝ → E} {u : ℂ} (h : HasCotangentAmplitude f F u)
    (hF : ContDiff ℝ (n + 1) F) (hu : 0 < u.re) :
    angleNumerator n F u = denominator (n + 1) u • (∫ x, f x) := by
  rw [h.integral_eq_angleIntegral]
  exact angleNumerator_eq_smul_integral n hF hu

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
