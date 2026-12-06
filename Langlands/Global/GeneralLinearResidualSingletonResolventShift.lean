import Langlands.Global.GeneralLinearResidualIntervalQuadraticParameter
import Langlands.Global.GeneralLinearResidualSingletonPlaneShift

/-! # The finite-radius singleton shift with a quadratic resolvent -/

noncomputable section

open Complex Filter Langlands.Analysis MeasureTheory Metric Set Submodule
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

/-- Real upper bound for the quadratic parameter on a strip along a unit direction. -/
def intervalLineQuadraticStripBound (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (b a : ℝ) : ℝ :=
  (‖intervalCentreEuclideanEquiv m d hm x‖ + max |b| |a|) ^ 2 +
    ∑ i, ∑ j : Fin (m i), intervalExponent (m i) j ^ 2

/-- In the vertical strip the quadratic block parameter obeys the real strip bound. -/
theorem re_intervalLineQuadraticParameter_le_of_mem_Icc (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    (w : IntervalCentreEuclideanSpace m d) {b a : ℝ} {ζ : ℂ} (hζ : ζ.re ∈ Icc b a) :
    (intervalLineQuadraticParameter hm x u w ζ).re ≤ intervalLineQuadraticStripBound hm x b a := by
  have hr : |ζ.re| ≤ max |b| |a| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le b).trans hζ.1),
      hζ.2.trans ((le_abs_self a).trans (le_max_right _ _))⟩
  have hnorm : ‖intervalCentreEuclideanEquiv m d hm x + ζ.re • u‖ ≤
      ‖intervalCentreEuclideanEquiv m d hm x‖ + max |b| |a| := by
    refine (norm_add_le _ _).trans ?_
    simpa only [norm_smul, hu, mul_one, Real.norm_eq_abs] using add_le_add le_rfl hr
  have hsq := (sq_le_sq₀ (norm_nonneg
    (intervalCentreEuclideanEquiv m d hm x + ζ.re • u))
    (by positivity : 0 ≤ ‖intervalCentreEuclideanEquiv m d hm x‖ + max |b| |a|)).mpr hnorm
  rw [← Complex.re_add_im ζ, re_intervalLineQuadraticParameter, intervalLineQuadraticStripBound]
  linarith [sq_nonneg ‖w + ζ.im • u‖]

/-- In the complex coordinate along the line the quadratic parameter is entire. -/
theorem differentiable_intervalLineQuadraticParameter (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) (u w : IntervalCentreEuclideanSpace m d) :
    Differentiable ℂ (intervalLineQuadraticParameter hm x u w) := by
  unfold intervalLineQuadraticParameter intervalCentreLine
  refine Differentiable.fun_sum (fun i _ => Differentiable.fun_sum (fun j _ => ?_))
  fun_prop

private theorem continuous_intervalLineQuadraticParameter_pair (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) (u : IntervalCentreEuclideanSpace m d) :
    Continuous (fun q : IntervalCentreEuclideanSpace m d × ℂ =>
      intervalLineQuadraticParameter hm x u q.1 q.2) := by
  simp_rw [intervalLineQuadraticParameter_eq, intervalBlockQuadraticParameter_eq]
  refine (continuous_finsetSum _ (fun i _ => ?_)).add_const _
  have hi : Continuous (fun w : IntervalCentreEuclideanSpace m d =>
      (((intervalCentreEuclideanEquiv m d hm).symm w).val i : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp
        (intervalCentreEuclideanEquiv m d hm).symm.toLinearMap.continuous_of_finiteDimensional))
  unfold intervalCentreLine
  exact continuous_const.mul (((continuous_const.add
    ((hi.comp continuous_fst).mul_const I)).add (continuous_snd.mul_const _)).pow 2)

set_option maxHeartbeats 450000 in
/-- The quadratic resolvent weights the wall integrals and the crossing-plane residues
on the right half-plane given by the strip bound. The difference between the wall
terms and the residue term agrees there with the difference of the horizontal
integrals, which is holomorphic on the larger half-plane with the squared radius
subtracted from the bound. -/
theorem singletonPlaneResolventShift (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c)
    (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {R : ℝ} (hR : 0 < R) {b a : ℝ} (hba : b ≤ a) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) :
    let q := fun h (v : (ℝ ∙ u)ᗮ) => singletonLinePole hm x t c h v
    let P := S.filter fun h => b < (q h 0).re ∧ (q h 0).re < a
    let p := fun (v : (ℝ ∙ u)ᗮ) ζ => intervalLineQuadraticParameter hm x u v ζ
    let F := fun (v : (ℝ ∙ u)ᗮ) ζ => g v ζ / ∏ h ∈ S, singletonLineFactor hm x u t h v ζ
    let C := singletonPlaneResidueCoefficient hm x t hu c S g
    let B := intervalLineQuadraticStripBound hm x b a
    let H := fun v : (ℝ ∙ u)ᗮ => √(R ^ 2 - ‖v‖ ^ 2)
    let μ := (volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)).prod
      (volume.restrict (Ioc b a))
    let w := fun y => ((unitLineCoordinates u hu).symm y).1
    let wallPoint := fun (r : ℝ) y => (r : ℂ) + ((unitLineCoordinates u hu).symm y).2 * I
    let edgePoint := fun (ε : ℝ) (s : (ℝ ∙ u)ᗮ × ℝ) =>
      (s.2 : ℂ) + (ε * H s.1 : ℝ) * I
    ∀ hrank : ∀ h : P, d t = d h,
    let V := fun h : P => (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ
    (∀ h ∈ S, (q h 0).re ≠ b ∧ (q h 0).re ≠ a) →
    (∀ᵐ v ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      DifferentiableOn ℂ (g v) (Icc b a ×ℂ Icc (-H v) (H v))) →
    IntegrableOn (fun y => F (w y) (wallPoint a y)) (closedBall 0 R) →
    IntegrableOn (fun y => F (w y) (wallPoint b y)) (closedBall 0 R) →
    (∀ ε : ℝ, ε ^ 2 = 1 → Integrable (fun s => F s.1 (edgePoint ε s)) μ) →
    (∀ h : P, StronglyMeasurable (fun y : V h => C h y) ∧
      IntegrableOn (fun y : V h => C h y) (ball 0 R)
        (volume (α := (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ))) →
    let wall := fun (r : ℝ) (z : ℂ) =>
      ∫ y in closedBall (0 : IntervalCentreEuclideanSpace m d) R,
        F (w y) (wallPoint r y) / (z - p (w y) (wallPoint r y))
    let residue := fun z : ℂ => ∑ h ∈ P.attach,
      √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) •
        (∫ y : V h in ball 0 R, C h y / (z - p (w y) (q h (w y))))
    let edge := fun (ε : ℝ) (z : ℂ) =>
      ∫ v in closedBall (0 : (ℝ ∙ u)ᗮ) R,
        horizontalSegmentIntegral (fun ζ => F v ζ / (z - p v ζ)) b a (ε * H v)
    DifferentiableOn ℂ (fun z => edge 1 z - edge (-1) z) {z | B - R ^ 2 < z.re} ∧
      ∀ z : ℂ, B < z.re →
        I * wall a z - I * wall b z - (2 * Real.pi : ℂ) * I * residue z = edge 1 z - edge (-1) z := by
  intro q P p F C B H μ w wallPoint edgePoint hrank V hwalls hg ha hb hedges hC wall residue edge
  have hedge (ε : ℝ) (hε : ε ^ 2 = 1) :
      DifferentiableOn ℂ (edge ε) {z | B - R ^ 2 < z.re} :=
    differentiableOn_singletonHorizontalResolvent hm x hu hR.le hba hε F (hedges ε hε)
  refine ⟨(hedge 1 (by norm_num)).sub (hedge (-1) (by norm_num)), ?_⟩
  intro z hz
  have hB (v : (ℝ ∙ u)ᗮ) {ζ : ℂ} (hζ : ζ.re ∈ Icc b a) : (p v ζ).re ≤ B :=
    re_intervalLineQuadraticParameter_le_of_mem_Icc hm x hu v (b := b) (a := a) (ζ := ζ) hζ
  have hp {Y : Type} [TopologicalSpace Y] {v : Y → (ℝ ∙ u)ᗮ} {ζ : Y → ℂ}
      (hv : Continuous v) (hζ : Continuous ζ) : Continuous (fun y => p (v y) (ζ y)) := by
    have hvc : Continuous (fun y => (v y : IntervalCentreEuclideanSpace m d)) :=
      continuous_subtype_val.comp hv
    have hpair : Continuous (fun y : Y => ((v y : IntervalCentreEuclideanSpace m d), ζ y)) :=
      hvc.prodMk hζ
    have hcomp := (continuous_intervalLineQuadraticParameter_pair (d := d) hm x u).comp hpair
    simpa only [Function.comp_def, p] using hcomp
  have hweight {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      {ν : Measure Y} {v : Y → (ℝ ∙ u)ᗮ} {ζ f : Y → ℂ}
      (hv : Continuous v) (hζ : Continuous ζ) (hf : Integrable f ν)
      (hre : ∀ᵐ y ∂ν, (ζ y).re ∈ Icc b a) :
      Integrable (fun y => f y / (z - p (v y) (ζ y))) ν :=
    integrable_complexSpectralCauchyIntegrand
      (p := fun y => p (v y) (ζ y)) (B := B) (hp hv hζ).measurable hf
      (hre.mono fun y hy => hB (v y) (ζ := ζ y) hy) hz
  let gz := fun v ζ => g v ζ / (z - p v ζ)
  let Fz := fun (v : (ℝ ∙ u)ᗮ) ζ => gz v ζ / ∏ h ∈ S, singletonLineFactor hm x u t h v ζ
  let Cz := singletonPlaneResidueCoefficient hm x t hu c S gz
  have hFz (v : (ℝ ∙ u)ᗮ) (ζ : ℂ) : Fz v ζ = F v ζ / (z - p v ζ) := by
    change (g v ζ / _) / _ = (g v ζ / _) / _
    exact div_right_comm _ _ _
  have hFz_fun (v : (ℝ ∙ u)ᗮ) : Fz v = fun ζ => F v ζ / (z - p v ζ) :=
    funext (hFz v)
  have hCz (h : Fin k) (y : IntervalCentreEuclideanSpace m d) :
      Cz h y = C h y / (z - p (w y) (q h (w y))) := by
    simp only [Cz, C, singletonPlaneResidueCoefficient, gz, w, q]
    exact div_right_comm _ _ _
  have hgz : ∀ᵐ v ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      DifferentiableOn ℂ (gz v) (Icc b a ×ℂ Icc (-H v) (H v)) := by
    filter_upwards [hg] with v hv
    have hd : Differentiable ℂ (fun ζ => z - p v ζ) :=
      (differentiable_const z).sub (differentiable_intervalLineQuadraticParameter hm x u v)
    apply hv.div hd.differentiableOn
    intro ζ hζ heq
    have hre := congrArg Complex.re (sub_eq_zero.mp heq)
    exact (not_le_of_gt hz) (hre ▸ hB v (ζ := ζ) (mem_reProdIm.mp hζ).1)
  have hcoord := (unitLineCoordinates u hu).symm.toLinearMap.continuous_of_finiteDimensional
  have hw : Continuous w := continuous_fst.comp hcoord
  have hwp (r : ℝ) : Continuous (wallPoint r) :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp hcoord)).mul_const I)
  have hwall (r : ℝ) (hr : r ∈ Icc b a)
      (hint : IntegrableOn (fun y => F (w y) (wallPoint r y)) (closedBall 0 R)) :
      IntegrableOn (fun y => Fz (w y) (wallPoint r y)) (closedBall 0 R) := by
    simp only [hFz]
    refine hweight hw (hwp r) hint (Eventually.of_forall fun y => ?_)
    simpa [wallPoint, Complex.add_re, Complex.mul_re] using hr
  have hH : Continuous H :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  have hEdgeInt (ε : ℝ) (hε : ε ^ 2 = 1) :
      IntegrableOn (fun v => horizontalSegmentIntegral (Fz v) b a (ε * H v))
        (closedBall (0 : (ℝ ∙ u)ᗮ) R) := by
    have hep : Continuous (edgePoint ε) :=
      (Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (hH.comp continuous_fst))).mul_const I)
    have hre : ∀ᵐ s ∂μ, (edgePoint ε s).re ∈ Icc b a := by
      dsimp only [μ]
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet.prod measurableSet_Ioc)]
        with s hs
      simpa [edgePoint, Complex.add_re, Complex.mul_re] using Ioc_subset_Icc_self hs.2
    have hint := hweight continuous_fst hep (hedges ε hε) hre
    have hslice (v : (ℝ ∙ u)ᗮ) :
        horizontalSegmentIntegral (Fz v) b a (ε * H v) =
          ∫ r in Ioc b a, F v (edgePoint ε (v, r)) / (z - p v (edgePoint ε (v, r))) := by
      simp only [horizontalSegmentIntegral, intervalIntegral.integral_of_le hba, hFz, edgePoint]
    simp only [hslice, IntegrableOn]
    exact hint.integral_prod_left
  have hPlane (h : P) : StronglyMeasurable (fun y : V h => Cz h y) ∧
      IntegrableOn (fun y : V h => Cz h y) (ball 0 R)
        (volume (α := (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ)) := by
    have hv : Continuous (fun y : V h => w y) := hw.comp continuous_subtype_val
    have hq : Continuous (q h) := by
      dsimp only [q, singletonLinePole]
      exact (continuous_const.sub ((Complex.continuous_ofReal.comp
        ((intervalCentreDifference hm t h).continuous.comp continuous_subtype_val)).mul_const I)).div_const _
    have hζ := hq.comp hv
    have hre (y : V h) : (q h (w y)).re ∈ Icc b a := by
      have hh := (Finset.mem_filter.mp h.property).2
      have heq : (q h (w y)).re = (q h 0).re := by
        simp only [q, singletonLinePole_re]
      exact heq.symm ▸ ⟨hh.1.le, hh.2.le⟩
    simp only [hCz]
    exact ⟨(hC h).1.div (continuous_const.sub (hp hv hζ)).stronglyMeasurable,
      hweight hv hζ (hC h).2 (Eventually.of_forall hre)⟩
  have hshift := setIntegral_singletonPlaneShift hm x ht hu hc hdir S htS hsep hclose
    hR hba gz hrank hwalls hgz
    (hwall a ⟨hba, le_rfl⟩ ha) (hwall b ⟨le_rfl, hba⟩ hb)
    (by simpa only [one_mul] using hEdgeInt 1 (by norm_num))
    (by simpa only [neg_mul, one_mul] using hEdgeInt (-1) (by norm_num)) hPlane
  change I * (∫ y in closedBall (0 : IntervalCentreEuclideanSpace m d) R,
      Fz (w y) (wallPoint a y)) -
      I * (∫ y in closedBall (0 : IntervalCentreEuclideanSpace m d) R, Fz (w y) (wallPoint b y)) =
    (2 * Real.pi : ℂ) * I * (∑ h ∈ P.attach,
      √((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) •
        (∫ y : V h in ball 0 R, Cz h y)) +
      ((∫ v in closedBall (0 : (ℝ ∙ u)ᗮ) R, horizontalSegmentIntegral (Fz v) b a (H v)) -
        ∫ v in closedBall (0 : (ℝ ∙ u)ᗮ) R, horizontalSegmentIntegral (Fz v) b a (-H v)) at hshift
  apply sub_eq_iff_eq_add'.mpr
  simpa only [wall, residue, edge, one_mul, neg_mul, hFz_fun, hCz] using hshift

end Langlands.Global.GeneralLinearResidual
