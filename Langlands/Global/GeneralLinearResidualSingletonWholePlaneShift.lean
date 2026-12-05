import Langlands.Analysis.VerticalLineShiftSimplePoles
import Langlands.Global.GeneralLinearResidualSingletonPlaneShift

/-!
# Integrable singleton shift over the whole imaginary planes

The one-variable residue formula on each transverse slice gives the shift
on the full Euclidean wall by Fubini. The same projection as at finite
radius sends each slice residue to the imaginary crossing plane.
-/

noncomputable section

open Complex Filter Langlands.Analysis MeasureTheory Metric Set Submodule
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

/-- The integrand on the wall of real coordinate `a`, expressed in the
Euclidean centre space by the inverse unit-line coordinates. -/
def intervalCentreWallIntegrand {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    (F : (ℝ ∙ u)ᗮ → ℂ → ℂ) (a : ℝ) (y : IntervalCentreEuclideanSpace m d) : ℂ :=
  let p := (unitLineCoordinates u hu).symm y
  F p.1 (a + p.2 * I)

/-- Shift across the strip containing the listed singleton crossings. If
both Euclidean wall integrands and each plane residue are integrable, the
one-variable formula applies on almost every slice with a holomorphic
numerator and decaying horizontal integrals. The resulting formula uses
untruncated Euclidean integrals on the walls and on the crossing planes. -/
theorem integral_singletonPlaneShift (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c) (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {b a : ℝ} (hba : b ≤ a) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) :
    let q := fun h (w : (ℝ ∙ u)ᗮ) =>
      singletonLinePole hm x t c h (w : IntervalCentreEuclideanSpace m d)
    let D := fun h (w : (ℝ ∙ u)ᗮ) ζ =>
      singletonLineFactor hm x u t h (w : IntervalCentreEuclideanSpace m d) ζ
    let F := fun w ζ => g w ζ / ∏ h ∈ S, D h w ζ
    let C := singletonPlaneResidueCoefficient hm x t hu c S g
    ∀ hrank : ∀ h : S, d t = d h,
    let V := fun h : S => (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ
    (∀ h ∈ S, b < (q h 0).re ∧ (q h 0).re < a) →
    (∀ᵐ w : (ℝ ∙ u)ᗮ, DifferentiableOn ℂ (g w) (Icc b a ×ℂ univ)) →
    Integrable (intervalCentreWallIntegrand hu F a) →
    Integrable (intervalCentreWallIntegrand hu F b) →
    (∀ᵐ w : (ℝ ∙ u)ᗮ,
      Tendsto (fun T => horizontalSegmentIntegral (F w) b a (-T)) atTop (𝓝 0) ∧
      Tendsto (fun T => horizontalSegmentIntegral (F w) b a T) atTop (𝓝 0)) →
    (∀ h : S, Integrable (fun y : V h => C h y)
      (volume (α := (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ))) →
    I * (∫ y, intervalCentreWallIntegrand hu F a y) -
      I * (∫ y, intervalCentreWallIntegrand hu F b y) =
      (2 * Real.pi : ℂ) * I * (∑ h ∈ S.attach,
        √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) • (∫ y : V h, C h y)) := by
  intro q D F C hrank V hcross hg ha hb hhorizontal hC
  let e := unitLineCoordinates u hu
  have he := measurePreserving_unitLineCoordinates hu
  let wall (r : ℝ) (p : (ℝ ∙ u)ᗮ × ℝ) := F p.1 (r + p.2 * I)
  have hwall_eval (r : ℝ) (p : (ℝ ∙ u)ᗮ × ℝ) :
      intervalCentreWallIntegrand hu F r (e p) = wall r p := by
    simp only [e, intervalCentreWallIntegrand, LinearEquiv.symm_apply_apply, wall]
  have hwall_int (r : ℝ) (hr : Integrable (intervalCentreWallIntegrand hu F r)) :
      Integrable (wall r) (volume.prod volume) := by
    have hcomp := he.integrable_comp_of_integrable hr
    change Integrable (fun p => intervalCentreWallIntegrand hu F r (e p)) (volume.prod volume) at hcomp
    simpa only [hwall_eval] using hcomp
  have ha_prod := hwall_int a ha
  have hb_prod := hwall_int b hb
  have hwall_fubini (r : ℝ) (hr : Integrable (wall r) (volume.prod volume)) :
      (∫ y, intervalCentreWallIntegrand hu F r y) = ∫ w, verticalLineIntegral (F w) r := by
    have hchange := he.integral_comp (measurableEmbedding_unitLineCoordinates hu)
      (intervalCentreWallIntegrand hu F r)
    change (∫ p, intervalCentreWallIntegrand hu F r (e p) ∂(volume.prod volume)) = _ at hchange
    rw [← hchange]
    simp only [hwall_eval, integral_prod _ hr, verticalLineIntegral, wall]
  have hne (h : S) : t ≠ (h : Fin k) := fun eq => htS (eq ▸ h.property)
  have hslope (h : S) : intervalCentreDifference hm t h u = c := hdir h (hne h).symm
  have hpos (h : S) : 0 < intervalCentreDifference hm t h u := (hslope h).symm ▸ hc
  let proj (h : S) (w : (ℝ ∙ u)ᗮ) : V h := singletonCrossingProjection hm (hne h) (hrank h) (hpos h) w
  let A (h : S) (w : (ℝ ∙ u)ᗮ) := c⁻¹ • C h (proj h w)
  have hterm (h : S) : Integrable (A h) ∧
      (∫ w, A h w) = √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) • (∫ y : V h, C h y) := by
    have hp := measurePreserving_singletonCrossingProjection hm (hne h) (hrank h) hu (hpos h)
    have hscaled := (hC h).smul_measure
      (c := ENNReal.ofReal (‖intervalCentreDifferenceNormal hm (hrank h)‖⁻¹)) ENNReal.ofReal_ne_top
    have hcomp := hp.integrable_comp_of_integrable hscaled
    have hbase := (integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hpos h))).ne' ENNReal.ofReal_ne_top).mp hcomp
    refine ⟨hbase.smul c⁻¹, ?_⟩
    have hmap := integral_map hp.measurable.aemeasurable (f := fun y : V h => C h y)
      (hp.map_eq.symm ▸ hscaled.aestronglyMeasurable)
    rw [hp.map_eq, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _)),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos h).le), hslope h,
      inv_norm_intervalCentreDifferenceNormal hm (hne h) (hrank h)] at hmap
    simpa only [A, proj, integral_smul] using hmap.symm
  have hC_eval (h : S) (w : (ℝ ∙ u)ᗮ) :
      C h (proj h w) = g w (q h w) / ∏ j ∈ S.erase h, D j w (q h w) := by
    have hw : (e.symm (proj h w : IntervalCentreEuclideanSpace m d)).1 = w := by
      change (e.symm (singletonCrossingProjection hm (hne h) (hrank h) (hpos h) w :
        IntervalCentreEuclideanSpace m d)).1 = w
      rw [coe_singletonCrossingProjection_eq_pole hm x, ← unitLineCoordinates_apply hu
        (w, (singletonLinePole hm x t (intervalCentreDifference hm t h u) h w).im)]
      exact congrArg Prod.fst (e.symm_apply_apply _)
    change (let v := (e.symm (proj h w : IntervalCentreEuclideanSpace m d)).1
      g v (q h v) / ∏ j ∈ S.erase h, D j v (q h v)) = _
    rw [hw]
  have hprod (T : Finset (Fin k)) (hTS : T ⊆ S) (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) :
      (∏ h ∈ T, D h w ζ) = (∏ _h ∈ T, (c : ℂ)) * ∏ h ∈ T, (ζ - q h w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h hh => ?_
    exact singletonLineFactor_eq_mul_sub hm x u ht hc.ne' (hdir h (fun eq => htS (eq ▸ hTS hh))) w ζ
  let K : ℂ := ∏ _h ∈ S, (c : ℂ)
  have hline : ∀ᵐ w : (ℝ ∙ u)ᗮ,
      I * verticalLineIntegral (F w) a - I * verticalLineIntegral (F w) b =
        (2 * Real.pi : ℂ) * I * ∑ h ∈ S.attach, A h w := by
    filter_upwards [hg, ha_prod.prod_right_ae, hb_prod.prod_right_ae, hhorizontal] with w hw hwa hwb hh
    let p := fun h => q h w
    let G := fun ζ => g w ζ / K
    have hq : Set.InjOn p S := singletonLinePole_injOn_of_close hm x t hc.ne' S hsep hclose w
    let poles := S.image p
    have hp : ∀ z ∈ poles, b < z.re ∧ z.re < a := by
      intro z hz
      obtain ⟨h, hmS, rfl⟩ := Finset.mem_image.mp hz
      simpa only [p, q, singletonLinePole_re] using hcross h hmS
    have hF (ζ : ℂ) : G ζ / (∏ z ∈ poles, (ζ - z)) = F w ζ := by
      rw [show (∏ z ∈ poles, (ζ - z)) = ∏ h ∈ S, (ζ - q h w) from Finset.prod_image hq]
      simp only [G, F, div_div, hprod S (Subset.rfl), K]
    have hsum : (∑ z ∈ poles, simplePoleCoefficient G poles z) = ∑ h ∈ S.attach, A h w := by
      rw [show poles = S.image p from rfl, Finset.sum_image hq, ← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro h _
      have herase := Finset.mul_prod_erase S (fun _ => (c : ℂ)) h.property
      rw [simplePoleCoefficient_image G S p hq h.property]
      simp only [indexedPoleCoefficient, A, hC_eval, G, div_div, p,
        hprod (S.erase h) (Finset.erase_subset _ _), Complex.real_smul, ofReal_inv, K]
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, ← herase, mul_inv]
      ring
    have hshift := verticalLineIntegral_sub_eq_residues poles G hba hp (hw.div_const K)
      (by simpa only [hF] using hwa) (by simpa only [hF] using hwb)
      (by simpa only [horizontalSegmentIntegral, hF] using hh.1)
      (by simpa only [horizontalSegmentIntegral, hF] using hh.2)
    simpa only [hF, hsum] using hshift
  rw [hwall_fubini a ha_prod, hwall_fubini b hb_prod]
  have hFubini :
      I * (∫ w, verticalLineIntegral (F w) a) - I * (∫ w, verticalLineIntegral (F w) b) =
        (2 * Real.pi : ℂ) * I * (∫ w, ∑ h ∈ S.attach, A h w) := by
    have hia : Integrable (fun w => verticalLineIntegral (F w) a) := ha_prod.integral_prod_left
    have hib : Integrable (fun w => verticalLineIntegral (F w) b) := hb_prod.integral_prod_left
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hia.const_mul I) (hib.const_mul I),
      ← integral_const_mul]
    exact integral_congr_ae hline
  rw [hFubini, integral_finsetSum _ (fun h _ => (hterm h).1)]
  simp only [fun h => (hterm h).2]

end Langlands.Global.GeneralLinearResidual
