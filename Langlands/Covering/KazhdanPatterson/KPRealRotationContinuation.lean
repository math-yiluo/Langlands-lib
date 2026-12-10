import Langlands.Analysis.CompactTranslationDerivative
import Langlands.Covering.KazhdanPatterson.KPRealRotationFourier
import Langlands.LocalFactor.Archimedean.GammaSimplePoles
import Langlands.Representation.NormalizedIntertwining.Archimedean.SmoothRealAngleContinuation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The normalized angle transform on the real double rotation circle -/

noncomputable section

open MeasureTheory Set
open scoped Real Topology

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

local notation "R" => KPRealRotationCircle

private def rotationAngleAmplitude (δ : ℝ) (F : C(R, ℂ)) (θ : ℝ) : C(R, ℂ) :=
  kpRealRotationTranslate ((θ + δ : ℝ) : R) F

private theorem continuous_rotationAngleAmplitude (δ : ℝ) (F : C(R, ℂ)) :
    Continuous (rotationAngleAmplitude δ F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × R => F (((p.1 + δ : ℝ) : R) + p.2))
  exact F.continuous.comp (((AddCircle.continuous_mk' (4 * π)).comp
    (continuous_fst.add continuous_const)).add continuous_snd)

private theorem contDiff_rotationAngleAmplitude (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) :
    ContDiff ℝ 1 (rotationAngleAmplitude δ F) := by
  let f : ℝ → ℂ := fun t => F (t : R)
  have hf : ContDiff ℝ 1 f := hF
  have hper : Function.Periodic (deriv f) (4 * π) := fun t => by
    rw [← deriv_comp_add_const, show (fun s => f (s + 4 * π)) = f from
      funext fun s => congrArg F (AddCircle.coe_add_period (4 * π) s)]
  let DF : C(R, ℂ) := ⟨hper.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (4 * π))).continuous_iff.mpr
      hf.continuous_deriv_one⟩
  have hd (t : ℝ) : HasDerivAt (rotationAngleAmplitude δ F)
      (rotationAngleAmplitude δ DF t) t := by
    apply hasDerivAt_of_compactPointwise (continuous_rotationAngleAmplitude δ DF) _ t
    intro s x
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      change HasDerivAt (fun v : ℝ => F (((v + δ : ℝ) : R) + (x : R)))
        (hper.lift (((s + δ : ℝ) : R) + (x : R))) s
      simp only [← AddCircle.coe_add, Function.Periodic.lift_coe]
      change HasDerivAt (fun v : ℝ => f (v + δ + x)) (deriv f (s + δ + x)) s
      simpa only [one_smul, Function.comp_def, id_eq] using
        ((hf.differentiable (by simp) (s + δ + x)).hasDerivAt.scomp s
          (((hasDerivAt_id s).add_const δ).add_const x))
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
  rw [show deriv (rotationAngleAmplitude δ F) = rotationAngleAmplitude δ DF from
    funext fun t => (hd t).deriv]
  exact continuous_rotationAngleAmplitude δ DF

/-- The Taylor-subtracted angle integral with the real double-cover gamma ratio.
For `C¹` amplitudes the formula is holomorphic on `-1/2 < Re(u)`. -/
def kpRealRotationNormalizedAngle (δ : ℝ) (F : C(R, ℂ)) (u : ℂ) : C(R, ℂ) :=
  (gammaReal.denominator (2 * u + 2) / ((π : ℂ) * gammaReal.denominator (1 + 2 * u))) •
    angleNumerator 0 (rotationAngleAmplitude δ F) u

private theorem rotationGammaDenominator_ne_zero {u : ℂ} (hu : -(1 / 2 : ℝ) < u.re) :
    gammaReal.denominator (1 + 2 * u) ≠ 0 := by
  apply inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  linarith

/-- The normalized angle transform is holomorphic with values in the supremum-norm space. -/
theorem differentiableOn_kpRealRotationNormalizedAngle (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) :
    DifferentiableOn ℂ (kpRealRotationNormalizedAngle δ F) {u | -(1 / 2 : ℝ) < u.re} := by
  have hnum : Differentiable ℂ (fun u : ℂ => gammaReal.denominator (2 * u + 2)) :=
    gammaReal.entire.comp (by fun_prop)
  have hden : Differentiable ℂ (fun u : ℂ => (π : ℂ) * gammaReal.denominator (1 + 2 * u)) :=
    (gammaReal.entire.comp (by fun_prop)).const_mul _
  have hA := differentiableOn_angleNumerator 0 (contDiff_rotationAngleAmplitude δ hF)
  apply (hnum.differentiableOn.div hden.differentiableOn (fun u hu =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (rotationGammaDenominator_ne_zero hu))).smul
  exact hA.mono fun u hu => by
    change -(1 / 2 : ℝ) < u.re at hu
    simp only [Nat.zero_add, Nat.cast_one, mem_ofPred_eq]
    linarith

/-- In the convergence half-plane the transform satisfies the cleared gamma-ratio identity. -/
theorem kpRealRotationNormalizedAngle_spec (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) {u : ℂ} (hu : 0 < u.re) :
    gammaReal.denominator (1 + 2 * u) • kpRealRotationNormalizedAngle δ F u =
      gammaReal.denominator (2 * u) •
        ∫ θ in Ioo 0 π, angleIntegrand (fun θ => kpRealRotationTranslate ((θ + δ : ℝ) : R) F) u θ := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ := rotationGammaDenominator_ne_zero (u := u) (by linarith)
  have hA := angleNumerator_eq_smul_integral 0 (contDiff_rotationAngleAmplitude δ hF) hu
  have hden : Langlands.TruncatedMellin.denominator (0 + 1) u = u := by
    change Langlands.TruncatedMellin.denominator 1 u = u
    simp [Langlands.TruncatedMellin.denominator]
  rw [kpRealRotationNormalizedAngle, hA, hden, smul_smul, smul_smul,
    gammaReal_denominator_recurrence (2 * u)]
  congr 1
  field_simp [hπ, hΓ]

private theorem integrableOn_rotationAngleIntegrand (δ : ℝ) (F : C(R, ℂ)) {u : ℂ}
    (hu : 1 < u.re) : IntegrableOn (angleIntegrand (rotationAngleAmplitude δ F) u) (Ioo 0 π) := by
  have hweight : ContinuousOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1)) (Icc 0 π) := by
    intro θ hθ
    have hs : ContinuousAt (fun t : ℝ => (Real.sin t : ℂ)) θ :=
      (Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt
    have hsin : 0 ≤ (Real.sin θ : ℂ).re := by
      simpa only [Complex.ofReal_re] using Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hu' : 0 < (u - 1).re := by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hu
    have hp := Complex.continuousAt_cpow_const_of_re_pos (Or.inl hsin) hu'
    exact (hp.comp (f := fun t : ℝ => (Real.sin t : ℂ)) hs).continuousWithinAt
  exact ((hweight.smul (continuous_rotationAngleAmplitude δ F).continuousOn).integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem rotationFourierCoeff_spec (j : ℤ) (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) {u : ℂ} (hu : 1 < u.re) :
    gammaReal.denominator (1 + 2 * u) *
        kpRealRotationFourierCoeff j (kpRealRotationNormalizedAngle δ F u) =
      gammaReal.denominator (2 * u) *
        ((∫ θ in Ioo 0 π, angleIntegrand (fun θ => fourier j ((θ + δ : ℝ) : R)) u θ) *
          kpRealRotationFourierCoeff j F) := by
  let L := kpRealRotationFourierCoeff j
  calc
    _ = gammaReal.denominator (2 * u) * L (∫ θ in Ioo 0 π,
        angleIntegrand (fun θ => kpRealRotationTranslate ((θ + δ : ℝ) : R) F) u θ) := by
      simpa only [L, map_smul, smul_eq_mul] using
        congrArg L (kpRealRotationNormalizedAngle_spec δ hF (by linarith))
    _ = _ := by
      have hint : IntegrableOn
          (angleIntegrand (fun θ => kpRealRotationTranslate ((θ + δ : ℝ) : R) F) u)
          (Ioo 0 π) := integrableOn_rotationAngleIntegrand δ F hu
      rw [← L.integral_comp_comm hint]
      simp only [L, angleIntegrand, map_smul, smul_eq_mul,
        kpRealRotationFourierCoeff_translate, ← mul_assoc, integral_mul_const]

private theorem rotationAngle_eqOn_of_convergence {A B : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A {u | -(1 / 2 : ℝ) < u.re})
    (hB : DifferentiableOn ℂ B {u | -(1 / 2 : ℝ) < u.re})
    (h : ∀ u : ℂ, 1 < u.re → A u = B u) :
    EqOn A B {u | -(1 / 2 : ℝ) < u.re} := by
  have hopen : IsOpen {u : ℂ | -(1 / 2 : ℝ) < u.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {u : ℂ | -(1 / 2 : ℝ) < u.re} :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _).isPreconnected
  refine (hA.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hB.analyticOnNhd hopen) hpre (z₀ := 2) (by norm_num) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {u : ℂ | (1 : ℝ) < u.re} by norm_num)] with u hu
  exact h u hu

/-- Every odd Fourier coefficient of the transform is the corresponding coefficient
multiplied by the continued half-integer mode scalar. -/
theorem kpRealRotationFourierCoeff_normalizedAngle_odd (j : ℤ) (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) {u : ℂ} (hu : -(1 / 2 : ℝ) < u.re) :
    kpRealRotationFourierCoeff (2 * j + 1) (kpRealRotationNormalizedAngle δ F u) =
      kpRealHalfAngleModeScalar j δ u * kpRealRotationFourierCoeff (2 * j + 1) F := by
  refine rotationAngle_eqOn_of_convergence
    ((kpRealRotationFourierCoeff (2 * j + 1)).differentiable.comp_differentiableOn
      (differentiableOn_kpRealRotationNormalizedAngle δ hF))
    ((differentiableOn_kpRealHalfAngleModeScalar j δ).mul_const _) (fun v hv => ?_) hu
  apply mul_left_cancel₀ (rotationGammaDenominator_ne_zero (u := v) (by linarith))
  rw [← mul_assoc, kpRealHalfAngleModeScalar_spec j δ hv]
  simpa only [Function.comp_apply, fourier_kpRealRotationCircle_odd, mul_assoc] using
    rotationFourierCoeff_spec (2 * j + 1) δ hF hv

/-- A zero Fourier coefficient stays zero under the continued transform. -/
theorem kpRealRotationFourierCoeff_normalizedAngle_eq_zero (j : ℤ) (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) (hzero : kpRealRotationFourierCoeff j F = 0)
    {u : ℂ} (hu : -(1 / 2 : ℝ) < u.re) :
    kpRealRotationFourierCoeff j (kpRealRotationNormalizedAngle δ F u) = 0 := by
  refine rotationAngle_eqOn_of_convergence
    ((kpRealRotationFourierCoeff j).differentiable.comp_differentiableOn
      (differentiableOn_kpRealRotationNormalizedAngle δ hF))
    (differentiableOn_const (0 : ℂ)) (fun v hv => ?_) hu
  apply (mul_eq_zero.mp ?_).resolve_left (rotationGammaDenominator_ne_zero (u := v) (by linarith))
  simpa only [Function.comp_apply, hzero, mul_zero] using rotationFourierCoeff_spec j δ hF hv

/-- On antiperiodic amplitudes, composing the transforms at opposite shifts
and spectral parameters gives twice the input. The intermediate amplitude
is assumed to have a `C¹` real pullback. -/
theorem kpRealRotationNormalizedAngle_opposite (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R)))
    (hanti : kpRealRotationTranslate ((2 * π : ℝ) : R) F = -F)
    {u : ℂ} (hl : -(1 / 2 : ℝ) < u.re) (hr : u.re < 1 / 2)
    (hmid : ContDiff ℝ 1 (fun t : ℝ => kpRealRotationNormalizedAngle δ F u (t : R))) :
    kpRealRotationNormalizedAngle (-π - δ) (kpRealRotationNormalizedAngle δ F u) (-u) =
      (2 : ℂ) • F := by
  have hneg : -(1 / 2 : ℝ) < (-u).re := by rw [Complex.neg_re]; linarith
  apply kpRealRotation_ext_of_fourierCoeff
  intro j
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' j
  · have hz := kpRealRotationFourierCoeff_even_eq_zero k hanti
    simp only [map_smul, hz, smul_zero]
    exact kpRealRotationFourierCoeff_normalizedAngle_eq_zero (2 * k) (-π - δ) hmid
      (kpRealRotationFourierCoeff_normalizedAngle_eq_zero (2 * k) δ hF hz hl) hneg
  · simp only [map_smul, smul_eq_mul,
      kpRealRotationFourierCoeff_normalizedAngle_odd k (-π - δ) hmid hneg,
      kpRealRotationFourierCoeff_normalizedAngle_odd k δ hF hl, ← mul_assoc]
    rw [mul_comm (kpRealHalfAngleModeScalar k (-π - δ) (-u)),
      kpRealHalfAngleModeScalar_mul_opposite k δ hl hr]

end Langlands.KazhdanPatterson
