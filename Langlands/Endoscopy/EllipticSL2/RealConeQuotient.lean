import Langlands.Endoscopy.EllipticSL2.RealConeMeasure
import Langlands.Endoscopy.EllipticSL2.RealConeTransfer

/-! # Real cone integrals as orbital integrals with the quotient normalization -/

noncomputable section
open scoped MatrixGroups NNReal ENNReal
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] orbitMeasurable
attribute [local instance] sl2_locallyCompact sl2_secondCountable orbitBorel
set_option autoImplicit false

variable {x ε : ℝ} (hx : x ^ 2 = 1) (he : ε ^ 2 = 1)

/-- A group test pulled back to the logarithmic coordinates of the Jordan quotient. -/
def chartTest (hx : x ^ 2 = 1) (ε : ℝ) (f : groupTests) (p : ℝ × ℝ) : ℂ :=
  f.val (orb (chartLift hx ε p))

include he in
theorem chartTest_continuous (f : groupTests) : Continuous (chartTest hx ε f) :=
  (test_continuous matrixCoords_proper.continuous f).comp
    ((orb_continuous hx ε).comp (chartLift_continuous he hx))

theorem orb_chartLift {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    orb (chartLift hx ε (r,t)) = point hx he (r, vCoord (r ^ 2) (ε * Real.exp t)) := by
  have hp : 0 < ε * (ε * Real.exp t) := by
    rw [← mul_assoc, ← sq, he, one_mul]
    exact Real.exp_pos _
  have hb : (point hx he (r, vCoord (r ^ 2) (ε * Real.exp t))).val 0 1 = ε * Real.exp t := by
    change vCoord _ _ + ε * √(r ^ 2 + vCoord (r ^ 2) (ε * Real.exp t) ^ 2) = _
    rw [add_comm (r ^ 2), ← wCoord_eq (sq_pos_of_ne_zero hr) he hp]
    unfold wCoord vCoord
    ring
  refine eq_of_trace_top ?_ (chartLift_top he hx (r,t)).1
    ((chartLift_top he hx (r,t)).2.trans hb.symm) (hb.symm ▸ right_ne_zero_of_mul hp.ne')
  rw [(orb_trace_sign he _).1]
  simp [point, Matrix.trace_fin_two]
  ring

private theorem chartTest_change (f : groupTests) {r : ℝ} (hr : r ≠ 0) :
    let g := fun v => (radius (r,v))⁻¹ • f.val (point hx he (r,v))
    (Integrable g → Integrable (fun t => chartTest hx ε f (r,t))) ∧
    (∫ v, g v) = (∫ t, chartTest hx ε f (r,t)) ∧
    (∫ v, ‖g v‖) = (∫ t, ‖chartTest hx ε f (r,t)‖) := by
  intro g
  have hp : 0 < ε * ε := by rw [← sq, he]; norm_num
  have hε := right_ne_zero_of_mul hp.ne'
  have hbij := vCoord_bijective (sq_pos_of_ne_zero hr) he hp
  let v := fun t => vCoord (r ^ 2) (ε * Real.exp t)
  let w := fun t => wCoord (r ^ 2) (ε * Real.exp t)
  have hd (t : ℝ) (_ : t ∈ Set.univ) : HasDerivWithinAt v (w t) Set.univ t :=
    (vCoord_deriv (r ^ 2) hε t).hasDerivWithinAt
  have h (t : ℝ) : |w t| • g (v t) = chartTest hx ε f (r,t) := by
    have heq : |w t| = radius (r,v t) := by
      change |wCoord _ _| = √(r ^ 2 + v t ^ 2)
      rw [add_comm, ← wCoord_sq _ (mul_ne_zero hε (Real.exp_pos t).ne'), Real.sqrt_sq_eq_abs]
    have hne : radius (r,v t) ≠ 0 := (Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg (v t)))).ne'
    rw [heq, chartTest, orb_chartLift hx he hr, show g (v t) =
      (radius (r,v t))⁻¹ • f.val (point hx he (r,v t)) from rfl, smul_inv_smul₀ hne]
  have hn (t : ℝ) : |w t| • ‖g (v t)‖ = ‖chartTest hx ε f (r,t)‖ := by
    rw [← h, norm_smul |w t|, Real.norm_eq_abs |w t|, abs_abs, smul_eq_mul]
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul .univ hd hbij.1.injOn g
  have hv := integral_image_eq_integral_abs_deriv_smul .univ hd hbij.1.injOn g
  have hu := integral_image_eq_integral_abs_deriv_smul .univ hd hbij.1.injOn (fun y => ‖g y‖)
  have hu' : v '' Set.univ = Set.univ := Set.image_univ_of_surjective hbij.2
  simp only [hu', integrableOn_univ, setIntegral_univ, h, hn] at hi hv hu
  exact ⟨hi.mp, hv, hu⟩

include he in
theorem integrable_chartTest (f : groupTests) : Integrable (chartTest hx ε f) := by
  have hg := integrable hx he f
  apply (integrable_prod_iff (chartTest_continuous hx he f).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [volume.ae_ne (0 : ℝ), hg.prod_right_ae] with r hr hi
    exact (chartTest_change hx he f hr).1 hi
  · apply hg.integral_norm_prod_left.congr
    filter_upwards [volume.ae_ne (0 : ℝ)] with r hr using (chartTest_change hx he f hr).2.2

theorem integral_chartTest (f : groupTests) :
    (∫ p, chartTest hx ε f p) = form hx he f := by
  refine (integral_prod _ (integrable_chartTest hx he f)).trans ?_
  refine Eq.trans ?_ (integral_prod _ (integrable hx he f)).symm
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with r hr using (chartTest_change hx he f hr).2.1.symm

variable {hx} {ν : Measure (orbitQuotient (jordan hx ε))} [IsFiniteMeasureOnCompacts ν]
  [NeZero ν] (hν : ∀ g : SL(2, ℝ), MeasurePreserving (rightTranslate _ g) ν ν)
include he hν

omit [NeZero ν] in
theorem orbitFunction_eq (f : groupTests) :
    twistedOrbitFunction (MonoidHom.id _) (jordan hx ε) f.val =ᵐ[ν] chartTest hx ε f ∘ chart := by
  filter_upwards [ae_chart he hν] with q hq
  rw [Function.comp_apply, chartTest, chartLift_chart he hq]
  induction q using Quotient.inductionOn with
  | h g => rfl

theorem integrable_orbit (f : groupTests) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) (jordan hx ε) f.val) ν := by
  rw [integrable_congr (orbitFunction_eq he hν f),
    ← integrable_map_measure (chartTest_continuous hx he f).aestronglyMeasurable
      (chart_measurable hx ε).aemeasurable, map_chart he hν]
  exact (integrable_chartTest hx he f).smul_measure_nnreal

theorem orbitalIntegral_eq (f : groupTests) :
    orbitalIntegral (jordan hx ε) ν f.val = (quotientScale ν : ℝ) • form hx he f := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [integral_congr_ae (orbitFunction_eq he hν f)]
  change (∫ q, chartTest hx ε f (chart q) ∂ν) = _
  rw [← integral_map (chart_measurable hx ε).aemeasurable
    (chartTest_continuous hx he f).aestronglyMeasurable, map_chart he hν,
    integral_smul_nnreal_measure, integral_chartTest hx he]
  rfl

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
