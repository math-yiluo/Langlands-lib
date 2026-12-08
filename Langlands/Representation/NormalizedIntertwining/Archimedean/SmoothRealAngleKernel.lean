import Langlands.Representation.NormalizedIntertwining.Archimedean.RealAngleTransform
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The real rank-one angle integral for smooth amplitudes -/

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def cut : ℝ := Real.pi / 6

private theorem cut_pos : 0 < cut := div_pos Real.pi_pos (by norm_num)

private theorem cut_le_middle : cut ≤ Real.pi - cut := by
  unfold cut
  linarith [Real.pi_pos]

private def endpointAngle (t : ℝ) : ℝ := Real.arcsin (t / 2)

private def endpointJacobian (t : ℝ) : ℝ := (Real.sqrt (1 - (t / 2)^2))⁻¹

/-- The amplitude in the coordinate `t = 2 sin θ` near the lower endpoint. -/
def endpointAmplitude (F : ℝ → E) (t : ℝ) : E :=
  endpointJacobian t • F (endpointAngle t)

private theorem endpointAngle_zero : endpointAngle 0 = 0 := by
  simp [endpointAngle]

private theorem endpointAngle_one : endpointAngle 1 = cut := by
  unfold endpointAngle cut
  rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]

private theorem endpointSin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sin (endpointAngle t) = t / 2 := by
  apply Real.sin_arcsin <;> linarith [ht.1, ht.2]

private theorem endpointRadicand_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - (t / 2)^2 := by
  nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

private theorem hasDerivAt_endpointAngle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt endpointAngle (endpointJacobian t * (1 / 2)) t := by
  have h₁ : t / 2 ≠ -1 := by linarith [ht.1]
  have h₂ : t / 2 ≠ 1 := by linarith [ht.2]
  change HasDerivAt (fun x : ℝ => Real.arcsin (x / 2)) _ t
  simpa only [Function.comp_def, endpointJacobian, one_div, id_eq] using
    (Real.hasDerivAt_arcsin h₁ h₂).comp t ((hasDerivAt_id t).div_const 2)

/-- Smooth angle amplitudes give smooth endpoint amplitudes on the Mellin interval. -/
theorem contDiffOn_endpointAmplitude {m : ℕ∞ω} {F : ℝ → E} (hF : ContDiff ℝ m F) :
    ContDiffOn ℝ m (endpointAmplitude F) (Icc 0 1) := by
  intro t ht
  have h₁ : t / 2 ≠ -1 := by linarith [ht.1]
  have h₂ : t / 2 ≠ 1 := by linarith [ht.2]
  have hangle : ContDiffAt ℝ m endpointAngle t :=
    (Real.contDiffAt_arcsin h₁ h₂).comp t (by fun_prop)
  have hjac : ContDiffAt ℝ m endpointJacobian t := by
    have hpos := endpointRadicand_pos ht
    exact ((Real.contDiffAt_sqrt hpos.ne').comp t (by fun_prop)).inv
      (Real.sqrt_pos.2 hpos).ne'
  exact (hjac.smul (hF.contDiffAt.comp t hangle)).contDiffWithinAt

/-- The real rank-one weight acting on an angle amplitude. -/
def angleIntegrand (F : ℝ → E) (u : ℂ) (θ : ℝ) : E :=
  (Real.sin θ : ℂ) ^ (u - 1) • F θ

private theorem endpoint_integrand (F : ℝ → E) (u : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (endpointJacobian t * (1 / 2)) • angleIntegrand F u (endpointAngle t) =
      (1 / 2 : ℂ) ^ u • ((t : ℂ) ^ (u - 1) • endpointAmplitude F t) := by
  have hsine : (Real.sin (endpointAngle t) : ℂ) = (t : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
    rw [endpointSin (Ioo_subset_Icc_self ht)]
    simp [div_eq_mul_inv]
  have hpow : (1 / 2 : ℂ) ^ (u - 1) * (1 / 2 : ℂ) = (1 / 2 : ℂ) ^ u := by
    calc
      _ = (1 / 2 : ℂ) ^ (u - 1) * (1 / 2 : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ (by norm_num), sub_add_cancel]
  rw [angleIntegrand, endpointAmplitude, ← Complex.coe_smul (endpointJacobian t * (1 / 2)),
    ← Complex.coe_smul (endpointJacobian t), ← mul_smul, ← mul_smul, ← mul_smul, hsine,
    Complex.mul_cpow_ofReal_nonneg ht.1.le (by norm_num)]
  push_cast
  congr 1
  calc
    _ = ((1 / 2 : ℂ) ^ (u - 1) * (1 / 2 : ℂ)) *
        ((t : ℂ) ^ (u - 1) * (endpointJacobian t : ℂ)) := by ring
    _ = _ := by rw [hpow, mul_assoc]

private theorem endpoint_integrable_and_integral (F : ℝ → E) (hF : Continuous F) {u : ℂ}
    (hu : 0 < u.re) :
    IntervalIntegrable (angleIntegrand F u) volume 0 cut ∧
      (∫ θ in 0..cut, angleIntegrand F u θ) =
        (1 / 2 : ℂ) ^ u • mellin ((Ioc 0 1).indicator (endpointAmplitude F)) u := by
  let j (t : ℝ) := endpointJacobian t * (1 / 2)
  have hcont : ContinuousOn endpointAngle (uIcc 0 1) := by
    unfold endpointAngle
    fun_prop
  have hdiff : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt endpointAngle (j t) t := by
    simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using
      fun t ht => hasDerivAt_endpointAngle (Ioo_subset_Icc_self ht)
  have hj : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ j t := by
    intro t _
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by norm_num)
  have heq : EqOn (fun t => j t • (angleIntegrand F u ∘ endpointAngle) t)
      (fun t : ℝ => (1 / 2 : ℂ) ^ u • ((t : ℂ) ^ (u - 1) • endpointAmplitude F t)) (uIoo 0 1) := by
    rw [uIoo_of_le zero_le_one]
    exact fun _ ht => endpoint_integrand F u ht
  have hme : mellin ((Ioc 0 1).indicator (endpointAmplitude F)) u =
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (u - 1) • endpointAmplitude F t := by
    simp_rw [mellin, ← Set.indicator_smul, MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, integral_of_le zero_le_one]
  constructor
  · have hcont' : ContinuousOn (endpointAmplitude F) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (contDiffOn_endpointAmplitude (contDiff_zero.mpr hF)).continuousOn
    have hu' : -1 < (u - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hi := ((intervalIntegrable_cpow' (a := 0) (b := 1) hu').smul_continuousOn hcont').smul
      ((1 / 2 : ℂ) ^ u)
    have h := (integrable_deriv_smul_comp_iff_of_deriv_nonneg hcont hdiff hj).mp
      ((intervalIntegrable_congr_uIoo heq).mpr hi)
    simpa only [endpointAngle_zero, endpointAngle_one] using h
  · have h := integral_deriv_smul_comp_of_deriv_nonneg hcont hdiff hj (g := angleIntegrand F u)
    rw [endpointAngle_zero, endpointAngle_one] at h
    rw [← h, hme, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr_uIoo heq

private theorem middle_sin_pos {θ : ℝ} (hθ : θ ∈ Icc cut (Real.pi - cut)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨cut_pos.trans_le hθ.1, hθ.2.trans_lt (sub_lt_self _ cut_pos)⟩

/-- The part of the angle integral over `[π/6, 5π/6]`. -/
def middleIntegral (F : ℝ → E) (u : ℂ) : E :=
  ∫ θ in cut..(Real.pi - cut), angleIntegrand F u θ

/-- The angle integral splits into a nonsingular middle interval and two Mellin integrals. -/
theorem angle_integral_eq_mellin (F : ℝ → E) (hF : Continuous F) {u : ℂ} (hu : 0 < u.re) :
    (∫ θ in Ioo 0 Real.pi, angleIntegrand F u θ) =
      middleIntegral F u + (1 / 2 : ℂ) ^ u •
        (mellin ((Ioc 0 1).indicator (endpointAmplitude F)) u +
          mellin ((Ioc 0 1).indicator (endpointAmplitude (fun θ => F (Real.pi - θ)))) u) := by
  let FR θ := F (Real.pi - θ)
  have hFR : Continuous FR := hF.comp (continuous_const.sub continuous_id)
  obtain ⟨hleft, hleft_eq⟩ := endpoint_integrable_and_integral F hF hu
  obtain ⟨hright, hright_eq⟩ := endpoint_integrable_and_integral FR hFR hu
  have hreflect : (fun θ => angleIntegrand F u (Real.pi - θ)) = angleIntegrand FR u := by
    funext θ
    simp [angleIntegrand, FR, Real.sin_pi_sub]
  have hright' : IntervalIntegrable (angleIntegrand F u) volume (Real.pi - cut) Real.pi := by
    have hi := hright.comp_sub_left Real.pi
    rw [sub_zero, IntervalIntegrable.symm_iff, ← hreflect] at hi
    simpa only [sub_sub_cancel] using hi
  have hm : IntervalIntegrable (angleIntegrand F u) volume cut (Real.pi - cut) := by
    apply ContinuousOn.intervalIntegrable_of_Icc cut_le_middle
    exact ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.cpow_const
      fun θ hθ => Complex.ofReal_mem_slitPlane.2 (middle_sin_pos hθ)).smul hF.continuousOn
  have hright_eq' : (∫ θ in (Real.pi - cut)..Real.pi, angleIntegrand F u θ) =
      (1 / 2 : ℂ) ^ u • mellin ((Ioc 0 1).indicator (endpointAmplitude FR)) u := by
    rwa [← hreflect, integral_comp_sub_left, sub_zero] at hright_eq
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le Real.pi_pos.le,
    ← integral_add_adjacent_intervals (hleft.trans hm) hright',
    ← integral_add_adjacent_intervals hleft hm, hleft_eq, hright_eq', smul_add, middleIntegral]
  abel

/-- The real compact-picture transform is the split integral of a translated amplitude. -/
theorem angleTransform_eq_mellin (F : ℝ → ℂ) (hF : Continuous F) (a : ℝ) {u : ℂ}
    (hu : 0 < u.re) :
    angleTransform u F a =
      middleIntegral (fun θ => F (θ + a)) u + (1 / 2 : ℂ) ^ u •
        (mellin ((Ioc 0 1).indicator (endpointAmplitude (fun θ => F (θ + a)))) u +
          mellin ((Ioc 0 1).indicator (endpointAmplitude
            (fun θ => F (Real.pi - θ + a)))) u) := by
  simpa only [angleTransform, angleIntegrand, smul_eq_mul] using
    angle_integral_eq_mellin (fun θ => F (θ + a)) (hF.comp (continuous_id.add continuous_const)) hu

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
