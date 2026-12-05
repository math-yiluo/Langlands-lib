import Langlands.Global.GeneralLinearResidualSingletonCrossingMeasure

/-!
# Truncated singleton contour shift with crossing-plane integrals

The imaginary part of each crossed pole parametrizes the corresponding
hyperplane of centre differences. Integrating the residue on that plane
uses the original remaining factors and the Euclidean residue density.
-/

noncomputable section

open Complex Filter Langlands.Analysis MeasureTheory Metric Set Submodule

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

/-- The singleton residue coefficient without the crossing slope. Recover the
transverse point from the imaginary plane point `y`, then evaluate the numerator
and the remaining first-block factors at the pole on its line. -/
def singletonPlaneResidueCoefficient (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (t : Fin k) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1) (c : ℝ)
    (S : Finset (Fin k)) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) (h : Fin k)
    (y : IntervalCentreEuclideanSpace m d) : ℂ :=
  let w := ((unitLineCoordinates u hu).symm y).1
  let z := singletonLinePole hm x t c h w
  g w z / ∏ j ∈ S.erase h, singletonLineFactor hm x u t j w z

/-- Write the crossed residues of the truncated singleton shift as integrals
on the imaginary crossing planes. The two vertical walls use closed balls
and the plane residues use open balls. Each crossed interval has the same
block rank as the singleton, and its residue has density
`√(m t * m h / (m t + m h))` for the Euclidean measure on its plane. -/
theorem setIntegral_singletonPlaneShift (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c)
    (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {R : ℝ} (hR : 0 < R) {b a : ℝ} (hba : b ≤ a) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) :
    let q := fun h (w : (ℝ ∙ u)ᗮ) =>
      singletonLinePole hm x t c h (w : IntervalCentreEuclideanSpace m d)
    let P := S.filter fun h => b < (q h 0).re ∧ (q h 0).re < a
    let D := fun h (w : (ℝ ∙ u)ᗮ) ζ =>
      singletonLineFactor hm x u t h (w : IntervalCentreEuclideanSpace m d) ζ
    let F := fun w ζ => g w ζ / ∏ h ∈ S, D h w ζ
    let H := fun w : (ℝ ∙ u)ᗮ => √(R ^ 2 - ‖w‖ ^ 2)
    let C := singletonPlaneResidueCoefficient hm x t hu c S g
    ∀ hrank : ∀ h : P, d t = d h,
    let V := fun h : P => (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ
    (∀ h ∈ S, (q h 0).re ≠ b ∧ (q h 0).re ≠ a) →
    (∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      DifferentiableOn ℂ (g w) (Icc b a ×ℂ Icc (-H w) (H w))) →
    IntegrableOn (fun y => F ((unitLineCoordinates u hu).symm y).1
      (a + ((unitLineCoordinates u hu).symm y).2 * I)) (closedBall 0 R)
      (volume (α := IntervalCentreEuclideanSpace m d)) →
    IntegrableOn (fun y => F ((unitLineCoordinates u hu).symm y).1
      (b + ((unitLineCoordinates u hu).symm y).2 * I)) (closedBall 0 R)
      (volume (α := IntervalCentreEuclideanSpace m d)) →
    IntegrableOn (fun w => horizontalSegmentIntegral (F w) b a (H w)) (closedBall 0 R)
      (volume (α := (ℝ ∙ u)ᗮ)) →
    IntegrableOn (fun w => horizontalSegmentIntegral (F w) b a (-H w)) (closedBall 0 R)
      (volume (α := (ℝ ∙ u)ᗮ)) →
    (∀ h : P, StronglyMeasurable (fun y : V h => C h y) ∧
      IntegrableOn (fun y : V h => C h y) (ball 0 R)
        (volume (α := (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ))) →
    I * (∫ y in closedBall (0 : IntervalCentreEuclideanSpace m d) R,
          F ((unitLineCoordinates u hu).symm y).1 (a + ((unitLineCoordinates u hu).symm y).2 * I)) -
        I * (∫ y in closedBall (0 : IntervalCentreEuclideanSpace m d) R,
          F ((unitLineCoordinates u hu).symm y).1 (b + ((unitLineCoordinates u hu).symm y).2 * I)) =
      (2 * Real.pi : ℂ) * I * (∑ h ∈ P.attach,
        √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) •
          (∫ y : V h in ball 0 R, C h y)) +
        ((∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R, horizontalSegmentIntegral (F w) b a (H w)) -
          ∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R, horizontalSegmentIntegral (F w) b a (-H w)) := by
  intro q P D F H C hrank V hwalls hg ha hb htop hbot hC
  let B := closedBall (0 : (ℝ ∙ u)ᗮ) R
  have hne (h : P) : t ≠ (h : Fin k) := by
    intro eq
    exact htS (eq ▸ Finset.filter_subset _ _ h.property)
  have hslope (h : P) : intervalCentreDifference hm t h u = c := hdir h (hne h).symm
  have hpos (h : P) : 0 < intervalCentreDifference hm t h u := (hslope h).symm ▸ hc
  let proj (h : P) (w : (ℝ ∙ u)ᗮ) : V h := singletonCrossingProjection hm (hne h) (hrank h) (hpos h) w
  let cutoff (h : P) := proj h ⁻¹' ball 0 R
  have hcut (h : P) (w : (ℝ ∙ u)ᗮ) :
      w ∈ cutoff h ↔ w ∈ B ∧ -H w < (q h w).im ∧ (q h w).im < H w := by
    simpa only [B, cutoff, proj, mem_preimage, H, q, hslope h] using
      singletonCrossingProjection_mem_ball_iff hm x (hne h) (hrank h) hu (hpos h) w hR
  have hmeas (h : P) : MeasurableSet (cutoff h) :=
    isOpen_ball.measurableSet.preimage
      ((singletonCrossingProjection hm (hne h) (hrank h) (hpos h)).continuous.measurable.comp
        continuous_subtype_val.measurable)
  have hproj (h : P) (w : (ℝ ∙ u)ᗮ) :
      ((unitLineCoordinates u hu).symm (proj h w : IntervalCentreEuclideanSpace m d)).1 = w := by
    change ((unitLineCoordinates u hu).symm
      (singletonCrossingProjection hm (hne h) (hrank h) (hpos h) w :
        IntervalCentreEuclideanSpace m d)).1 = w
    rw [coe_singletonCrossingProjection_eq_pole hm x, ← unitLineCoordinates_apply hu
      (w, (singletonLinePole hm x t (intervalCentreDifference hm t h u) h w).im),
      LinearEquiv.symm_apply_apply]
  let A (h : P) := fun w : (ℝ ∙ u)ᗮ => c⁻¹ • C h (proj h w)
  have hA (h : P) (w : (ℝ ∙ u)ᗮ) :
      A h w = g w (q h w) / ((c : ℂ) * ∏ j ∈ S.erase h, D j w (q h w)) := by
    simp only [A, C, singletonPlaneResidueCoefficient, hproj, q, D, Complex.real_smul, ofReal_inv,
      div_eq_mul_inv, mul_inv]
    ring
  have hint (h : P) : IntegrableOn ((cutoff h).indicator (A h)) B := by
    have hp := (measurePreserving_singletonCrossingProjection hm (hne h) (hrank h) hu (hpos h)).restrict_preimage
      (s := ball 0 R) isOpen_ball.measurableSet
    have hscaled := (hC h).2.smul_measure
      (c := ENNReal.ofReal (‖intervalCentreDifferenceNormal hm (hrank h)‖⁻¹)) ENNReal.ofReal_ne_top
    rw [← Measure.restrict_smul] at hscaled
    have hcomp := hp.integrable_comp_of_integrable hscaled
    rw [Measure.restrict_smul] at hcomp
    have hbase := (integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hpos h))).ne' ENNReal.ofReal_ne_top).mp hcomp
    have hterm : IntegrableOn (A h) (cutoff h) := hbase.smul c⁻¹
    exact ((integrable_indicator_iff (hmeas h)).2 hterm).mono_measure Measure.restrict_le_self
  have hplane (h : P) :
      (∫ w in B, (cutoff h).indicator (A h) w) =
        √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) •
          (∫ y : V h in ball 0 R, C h y) := by
    have hsub : cutoff h ⊆ B := fun w hw => ((hcut h w).1 hw).1
    rw [setIntegral_indicator (hmeas h), inter_eq_right.mpr hsub]
    simp only [A, integral_smul]
    simpa only [cutoff, proj, hslope h, inv_norm_intervalCentreDifferenceNormal hm (hne h) (hrank h)] using
      setIntegral_singletonCrossingProjection hm (hne h) (hrank h) hu (hpos h) R (hC h).1
  have hsum :
      (∫ w in B, ∑ h ∈ P with -H w < (q h w).im ∧ (q h w).im < H w,
          g w (q h w) / ((c : ℂ) * ∏ j ∈ S.erase h, D j w (q h w))) =
        ∑ h ∈ P.attach, ∫ w in B, (cutoff h).indicator (A h) w := by
    rw [← integral_finsetSum _ (fun h _ => hint h)]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro w hw
    change (∑ h ∈ P with -H w < (q h w).im ∧ (q h w).im < H w,
      g w (q h w) / ((c : ℂ) * ∏ j ∈ S.erase h, D j w (q h w))) =
        ∑ h ∈ P.attach, (cutoff h).indicator (A h) w
    rw [Finset.sum_filter, ← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hheight : -H w < (q h w).im ∧ (q h w).im < H w
    · rw [ite_eq_left hheight, Set.indicator_of_mem ((hcut h w).2 ⟨hw, hheight⟩), hA]
    · have hnot : w ∉ cutoff h := fun hmem => hheight ((hcut h w).1 hmem).2
      rw [ite_eq_right hheight, Set.indicator_of_notMem hnot]
  have hshift := setIntegral_singletonBallShift hm x ht hu hc hdir S htS hsep hclose
    hR hba g hwalls hg ha hb htop hbot
  change _ = (2 * Real.pi : ℂ) * I * (∫ w in B,
      ∑ h ∈ P with -H w < (q h w).im ∧ (q h w).im < H w,
        g w (q h w) / ((c : ℂ) * ∏ j ∈ S.erase h, D j w (q h w))) + _ at hshift
  rw [hsum] at hshift
  simpa only [hplane] using hshift

end Langlands.Global.GeneralLinearResidual
