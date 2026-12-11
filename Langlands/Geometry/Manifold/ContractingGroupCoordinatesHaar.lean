import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Haar measure in contracting global group coordinates -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Geometry.Manifold

variable {T E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G]

/-- Group multiplication expressed in global vector-space coordinates. -/
def groupProductInGlobalCoordinates (e : E ≃ₜ G) (p : E × E) : E :=
  e.symm (e p.1 * e p.2)

variable (e : E ≃ₜ G) (he : e 0 = 1)
  (hm : ContDiff ℝ 1 (groupProductInGlobalCoordinates e))
  {l : Filter T} [NeBot l] (C : T → E ≃L[ℝ] E)
  (hC : ∀ x, Tendsto (fun t ↦ C t x) l (𝓝 0))
  (hprod : ∀ t x y, groupProductInGlobalCoordinates e (C t x, C t y) =
    C t (groupProductInGlobalCoordinates e (x, y)))

omit [FiniteDimensional ℝ E] in
include he hm hC hprod in
/-- Linear contraction commuting with the coordinate product forces all
left-translation Jacobians to have determinant one. -/
theorem det_fderiv_groupProductInGlobalCoordinates (x y : E) :
    (fderiv ℝ (fun z ↦ groupProductInGlobalCoordinates e (x, z)) y).det = 1 := by
  let M := groupProductInGlobalCoordinates e
  let L (x : E) := fun y : E ↦ M (x, y)
  have hL (x : E) : ContDiff ℝ 1 (L x) := hm.comp (contDiff_const.prodMk contDiff_id)
  have hD (x y : E) :
      fderiv ℝ (L x) y = (fderiv ℝ M (x, y)).comp (ContinuousLinearMap.inr ℝ E E) :=
    ((hm.differentiable one_ne_zero (x, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).fderiv
  have hCont : Continuous (fun p : E × E ↦ (fderiv ℝ (L p.1) p.2).det) := by
    simp_rw [hD]
    exact ContinuousLinearMap.continuous_det.comp
      ((hm.continuous_fderiv one_ne_zero).clm_comp continuous_const)
  have hdet (t : T) : (fderiv ℝ (L (C t x)) (C t y)).det = (fderiv ℝ (L x) y).det := by
    let B : E →L[ℝ] E := C t
    have heq : L (C t x) ∘ B = B ∘ L x := funext (hprod t x)
    have h₁ := (((hL (C t x)).differentiable one_ne_zero (B y)).hasFDerivAt.comp y
      B.hasFDerivAt).fderiv
    have h₂ := (B.hasFDerivAt.comp y (((hL x).differentiable one_ne_zero y).hasFDerivAt)).fderiv
    have h := h₁.symm.trans ((congrArg (fun f ↦ fderiv ℝ f y) heq).trans h₂)
    have hdet := congrArg ContinuousLinearMap.det h
    change LinearMap.det ((fderiv ℝ (L (C t x)) (B y)).toLinearMap.comp B.toLinearMap) =
      LinearMap.det (B.toLinearMap.comp (fderiv ℝ (L x) y).toLinearMap) at hdet
    rw [LinearMap.det_comp, LinearMap.det_comp] at hdet
    exact mul_right_cancel₀ (C t).toLinearEquiv.isUnit_det'.ne_zero (hdet.trans (mul_comm _ _))
  have hlim : Tendsto (fun t ↦ (fderiv ℝ (L (C t x)) (C t y)).det) l
      (𝓝 (fderiv ℝ (L 0) 0).det) :=
    hCont.continuousAt.tendsto.comp ((hC x).prodMk_nhds (hC y))
  have hval : (fderiv ℝ (L x) y).det = (fderiv ℝ (L 0) 0).det := by
    simpa only [hdet, tendsto_const_nhds_iff] using hlim
  have h0 : L 0 = id := by
    funext z
    change e.symm (e 0 * e z) = z
    rw [he, one_mul, e.symm_apply_apply]
  change (fderiv ℝ (L x) y).det = 1
  rw [hval, h0, fderiv_id, ContinuousLinearMap.det]
  exact LinearMap.det_id

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace E] [BorelSpace E]

include he hm hC hprod in
/-- In global vector-space coordinates with a smooth product and a
contracting linear automorphism family, additive Haar measure pushes
forward to left Haar measure on the group. -/
theorem isHaarMeasure_map_of_contractingGroupCoordinates (μ : Measure E) [μ.IsAddHaarMeasure] :
    (μ.map e).IsHaarMeasure := by
  have hi (x : E) : Function.Injective (fun y ↦ groupProductInGlobalCoordinates e (x, y)) :=
    e.symm.injective.comp ((mul_right_injective (e x)).comp e.injective)
  have hs (x : E) : Function.Surjective (fun y ↦ groupProductInGlobalCoordinates e (x, y)) :=
    e.symm.surjective.comp ((mul_left_surjective (e x)).comp e.surjective)
  have hmap (x : E) : μ.map (fun y ↦ groupProductInGlobalCoordinates e (x, y)) = μ := by
    let f := fun y ↦ groupProductInGlobalCoordinates e (x, y)
    have hf : ContDiff ℝ 1 f := hm.comp (contDiff_const.prodMk contDiff_id)
    have h := map_withDensity_abs_det_fderiv_eq_addHaar μ (s := univ)
      MeasurableSet.univ.nullMeasurableSet
        (fun y _ ↦ ((hf.differentiable one_ne_zero y).hasFDerivAt).hasFDerivWithinAt) (hi x).injOn
    rw [Measure.restrict_univ, image_univ, (hs x).range_eq, Measure.restrict_univ] at h
    have hEq : (fun y ↦ ENNReal.ofReal |(fderiv ℝ f y).det|) = fun _ ↦ 1 := by
      funext y
      change ENNReal.ofReal |(fderiv ℝ (fun z ↦ groupProductInGlobalCoordinates e (x, z)) y).det| = 1
      rw [det_fderiv_groupProductInGlobalCoordinates e he hm C hC hprod x y, abs_one, ENNReal.ofReal_one]
    rwa [hEq, withDensity_const, one_smul] at h
  have hLeft : Measure.IsMulLeftInvariant (μ.map e) := by
    constructor
    intro g
    obtain ⟨x, rfl⟩ := e.surjective g
    have hmul : Measurable (fun y : G ↦ e x * y) := (continuous_const.mul continuous_id).measurable
    have hmeas : Measurable (fun y ↦ groupProductInGlobalCoordinates e (x, y)) :=
      (hm.comp (contDiff_const.prodMk contDiff_id)).continuous.measurable
    rw [Measure.map_map hmul e.continuous.measurable]
    have heq : (fun y : G ↦ e x * y) ∘ e =
        e ∘ fun y ↦ groupProductInGlobalCoordinates e (x, y) := by
      funext y
      simp [groupProductInGlobalCoordinates]
    rw [heq, ← Measure.map_map e.continuous.measurable hmeas, hmap x]
  exact
    { toIsMulLeftInvariant := hLeft
      toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map μ e
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map (μ := μ) e.surjective }

end Langlands.Geometry.Manifold
