import Langlands.Covering.KazhdanPatterson.KPComplexPolarMellin
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The complex rank-one integral in Mellin coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Metric Set
open scoped ENNReal

/-- The disk radius corresponding to the polar radius of the unipotent coordinate. -/
def complexPolarRadius (ρ : ℝ) : ℝ :=
  (Real.sqrt (1 + ρ ^ 2))⁻¹

/-- The scalar rank-one kernel in the complex unipotent coordinate. -/
def complexPolarKernel (d : ℤ) (F : ℂ → ℂ) (u x : ℂ) : ℂ :=
  (complexPolarRadius ‖x‖ : ℂ) ^ (2 * u + 2) *
    (polarPhase d (Complex.arg x) *
      F (complexPolarRadius ‖x‖ • polarPhase 1 (Complex.arg x)))

private theorem complexPolarRadius_pos (ρ : ℝ) : 0 < complexPolarRadius ρ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private theorem complexPolarRadius_le_one (ρ : ℝ) : complexPolarRadius ρ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ρ]))

private theorem complexPolarRadius_lt_one {ρ : ℝ} (hρ : 0 < ρ) : complexPolarRadius ρ < 1 := by
  apply inv_lt_one_of_one_lt₀
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hρ])

private theorem complexPolarRadius_antitone : AntitoneOn complexPolarRadius (Ioi 0) := by
  intro ρ hρ σ hσ h
  apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
  apply Real.sqrt_le_sqrt
  gcongr
  exact (mem_Ioi.mp hρ).le

private theorem image_complexPolarRadius : complexPolarRadius '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨complexPolarRadius_pos ρ, complexPolarRadius_lt_one hρ⟩
  · intro ht
    have ht' : 1 < t⁻¹ := (one_lt_inv₀ ht.1).2 ht.2
    have hsq : 0 < (t⁻¹) ^ 2 - 1 := by nlinarith [sq_nonneg (t⁻¹ - 1)]
    refine ⟨Real.sqrt ((t⁻¹) ^ 2 - 1), Real.sqrt_pos.mpr hsq, ?_⟩
    rw [complexPolarRadius, Real.sq_sqrt hsq.le,
      show 1 + ((t⁻¹) ^ 2 - 1) = (t⁻¹) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_pos (zero_lt_one.trans ht'), inv_inv]

private theorem hasDerivAt_complexPolarRadius (ρ : ℝ) :
    HasDerivAt complexPolarRadius (-ρ * complexPolarRadius ρ ^ 3) ρ := by
  have h : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * ρ) ρ := by
    simpa using ((hasDerivAt_id ρ).pow 2).const_add 1
  have hs : Real.sqrt (1 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have heq : -(2 * ρ / (2 * Real.sqrt (1 + ρ ^ 2))) / Real.sqrt (1 + ρ ^ 2) ^ 2 =
      -ρ * complexPolarRadius ρ ^ 3 := by
    unfold complexPolarRadius
    field_simp [hs]
  rw [← heq]
  exact (h.sqrt (by positivity : 1 + ρ ^ 2 ≠ 0)).inv hs

private theorem complexPolarRadius_power (u : ℂ) (ρ : ℝ) :
    (complexPolarRadius ρ ^ 3 : ℝ) • (complexPolarRadius ρ : ℂ) ^ (2 * u - 1) =
      (complexPolarRadius ρ : ℂ) ^ (2 * u + 2) := by
  have h : (complexPolarRadius ρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (complexPolarRadius_pos ρ).ne'
  rw [Complex.real_smul, Complex.ofReal_pow, show 2 * u + 2 = 3 + (2 * u - 1) by ring,
    Complex.cpow_add _ _ h, Complex.cpow_ofNat]

private theorem complexPolarRadial_integrable (u : ℂ) (hu : 0 < u.re) :
    IntegrableOn (fun ρ : ℝ => ρ • (complexPolarRadius ρ : ℂ) ^ (2 * u + 2)) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioi
    (fun ρ _ => (hasDerivAt_complexPolarRadius ρ).hasDerivWithinAt)
    complexPolarRadius_antitone (fun t => (t : ℂ) ^ (2 * u - 1))
  rw [image_complexPolarRadius] at h
  refine (integrableOn_congr_fun (fun ρ _ => ?_) measurableSet_Ioi).1
    (h.1 ((intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one).2 ?_))
  · simp only [neg_mul, neg_neg, mul_smul, complexPolarRadius_power]
  · simp [Complex.sub_re, Complex.mul_re]
    linarith

private theorem measurable_polarPhase (d : ℤ) : Measurable (polarPhase d) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable

private theorem norm_polarPhase (d : ℤ) (θ : ℝ) : ‖polarPhase d θ‖ = 1 := by
  simp [polarPhase, Complex.norm_exp, Complex.mul_re]

private theorem polarRadius_mem_closedBall (ρ θ : ℝ) :
    complexPolarRadius ρ • polarPhase 1 θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_polarPhase, mul_one,
    Real.norm_of_nonneg (complexPolarRadius_pos ρ).le]
  exact complexPolarRadius_le_one ρ

private theorem complexPolarKernel_measurable (d : ℤ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (u : ℂ) : Measurable (complexPolarKernel d F u) := by
  have ht : Measurable (fun x : ℂ => complexPolarRadius ‖x‖) := by
    unfold complexPolarRadius
    fun_prop
  have hphase : ∀ e : ℤ, Measurable (fun x : ℂ => polarPhase e (Complex.arg x)) :=
    fun e => (measurable_polarPhase e).comp Complex.measurable_arg
  have hAmp : Measurable
      (fun x : ℂ => F (complexPolarRadius ‖x‖ • polarPhase 1 (Complex.arg x))) :=
    hF.domRestrict.measurable.comp
      ((ht.smul (hphase 1)).subtype_mk (h := fun x => polarRadius_mem_closedBall ‖x‖ (Complex.arg x)))
  exact ((Complex.measurable_ofReal.comp ht).pow_const _).mul ((hphase d).mul hAmp)

private theorem complexPolarKernel_polar (d : ℤ) (F : ℂ → ℂ) (u : ℂ) {p : ℝ × ℝ}
    (hp : p ∈ Complex.polarCoord.target) :
    complexPolarKernel d F u (Complex.polarCoord.symm p) =
      (complexPolarRadius p.1 : ℂ) ^ (2 * u + 2) *
        (polarPhase d p.2 * F (complexPolarRadius p.1 • polarPhase 1 p.2)) := by
  have hp' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := hp
  have harg : Complex.arg (Complex.polarCoord.symm p) = p.2 := by
    rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hp'.1 ⟨hp'.2.1, hp'.2.2.le⟩
  rw [complexPolarKernel, harg, Complex.norm_polarCoord_symm, abs_of_pos hp'.1]

private theorem polarIntegrable (d : ℤ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (u : ℂ) (hu : 0 < u.re) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • complexPolarKernel d F u (Complex.polarCoord.symm p))
      Complex.polarCoord.target := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
  have hbound := (complexPolarRadial_integrable u hu).norm.mul_prod
    (integrable_const C (μ := (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)))
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hbound
  refine hbound.mono' ?_ ?_
  · have hpolar : Measurable Complex.polarCoord.symm := by
      change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
      simp_rw [Complex.polarCoord_symm_apply]
      fun_prop
    exact (measurable_fst.smul ((complexPolarKernel_measurable d hF u).comp hpolar)).aestronglyMeasurable
  · refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)).mono ?_
    intro p hp
    rw [complexPolarKernel_polar d F u hp]
    simp only [norm_smul, norm_mul, norm_polarPhase, mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ (polarRadius_mem_closedBall p.1 p.2))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem integral_complexAngle (d : ℤ) (F : ℂ → ℂ) (t : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, polarPhase d θ * F (t • polarPhase 1 θ)) =
      complexAngularAverage d F t := by
  have hphase (e : ℤ) : Function.Periodic (polarPhase e) (2 * Real.pi) := by
    intro θ
    simp only [polarPhase, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [show (e : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      (e : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper : Function.Periodic (fun θ : ℝ => polarPhase d θ * F (t • polarPhase 1 θ))
      (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [hphase d θ, hphase 1 θ]
  have he := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at he
  rw [complexAngularAverage, ← he,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    integral_Ioc_eq_integral_Ioo]

/-- The complex rank-one kernel is integrable in the convergence half-plane, and its
volume integral is the Mellin transform of the weighted angular average. -/
def KPComplexPolarCoordinatesStatement : Prop :=
  ∀ (d : ℤ) (F : ℂ → ℂ), ContinuousOn F (closedBall 0 1) →
    ∀ u : ℂ, 0 < u.re →
      Integrable (complexPolarKernel d F u) ∧
        (∫ x, complexPolarKernel d F u x) =
          mellin ((Ioc 0 1).indicator (complexAngularAverage d F)) (2 * u)

theorem kpComplexPolarCoordinates : KPComplexPolarCoordinatesStatement := by
  intro d F hF u hu
  have hpolar := polarIntegrable d hF u hu
  constructor
  · refine ⟨(complexPolarKernel_measurable d hF u).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, ← Complex.lintegral_comp_polarCoord_symm]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ((hasFiniteIntegral_iff_norm _).1 hpolar.2)
    refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)).mono ?_
    intro p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (mem_Ioi.mp hp.1).le, ENNReal.ofReal_mul hp.1.le]
    rfl
  · rw [← Complex.integral_comp_polarCoord_symm]
    change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • complexPolarKernel d F u (Complex.polarCoord.symm p)) = _
    rw [IntegrableOn, Complex.polarCoord_target, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at hpolar
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hpolar]
    let A := complexAngularAverage d F
    calc
      _ = ∫ ρ in Ioi (0 : ℝ), ρ • ((complexPolarRadius ρ : ℂ) ^ (2 * u + 2) *
          A (complexPolarRadius ρ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
        calc
          _ = ∫ θ in Ioo (-Real.pi) Real.pi, ρ • ((complexPolarRadius ρ : ℂ) ^ (2 * u + 2) *
              (polarPhase d θ * F (complexPolarRadius ρ • polarPhase 1 θ))) :=
            setIntegral_congr_fun measurableSet_Ioo fun θ hθ => by
              rw [complexPolarKernel_polar d F u (p := (ρ, θ)) ⟨hρ, hθ⟩]
          _ = _ := by
            rw [integral_smul, integral_const_mul, integral_complexAngle]
      _ = ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (2 * u - 1) * A t := by
        rw [← image_complexPolarRadius,
          integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
            (fun ρ _ => (hasDerivAt_complexPolarRadius ρ).hasDerivWithinAt)
            complexPolarRadius_antitone]
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
        simp only [neg_mul, neg_neg, mul_smul, ← smul_mul_assoc, complexPolarRadius_power]
      _ = mellin ((Ioc 0 1).indicator A) (2 * u) := by
        unfold mellin
        simp only [smul_eq_mul]
        simp_rw [← indicator_mul_right (Ioc (0 : ℝ) 1) (fun t => (t : ℂ) ^ (2 * u - 1)) A]
        rw [integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict_of_subset (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1),
          integral_Ioc_eq_integral_Ioo]

end Langlands.KazhdanPatterson
