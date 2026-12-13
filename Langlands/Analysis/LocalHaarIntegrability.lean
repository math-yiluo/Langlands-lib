import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Local integrability in smooth Haar coordinates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The absolute Jacobian in coordinates given by a fixed linear identification. -/
def coordinateAbsJacobian (B : E ≃L[ℝ] F) (e : E → F) (x : E) : ℝ :=
  |(fderiv ℝ (B.symm ∘ e) x).det|

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem continuousOn_coordinateAbsJacobian (B : E ≃L[ℝ] F) {e : E → F} {s : Set E}
    (hs : IsOpen s) (he : ContDiffOn ℝ ∞ e s) :
    ContinuousOn (coordinateAbsJacobian B e) s := by
  have h : ContDiffOn ℝ ∞ (B.symm ∘ e) s := B.symm.contDiff.comp_contDiffOn he
  exact (ContinuousLinearMap.continuous_det.comp_continuousOn
    (h.continuousOn_fderiv_of_isOpen hs (by simp))).abs

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]

/-- Push local integrability through the smooth forward map of an open partial
homeomorphism. The pullback identity is only needed on its source. -/
theorem integrableAtFilter_of_smooth_coordinates (B : E ≃L[ℝ] F)
    (e : OpenPartialHomeomorph E F) (he : ContDiffOn ℝ ∞ e e.source)
    {x : E} (hx : x ∈ e.source) {f : F → G} {g : E → G}
    (h : ∀ y ∈ e.source, f (e y) = g y) (hg : IntegrableAtFilter g (𝓝 x) μ) :
    IntegrableAtFilter f (𝓝 (e x)) ν := by
  obtain ⟨s, hs, hg⟩ := hg
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) hs)
  let K := Metric.closedBall x r
  have hc : IsCompact K := isCompact_closedBall _ _
  have hsub : K ⊆ e.source := hK.trans inter_subset_left
  let φ : E → E := B.symm ∘ e
  have hφ : ContDiffOn ℝ ∞ φ e.source := B.symm.contDiff.comp_contDiffOn he
  have hi : InjOn φ K := fun _ hy _ hz hyz =>
    e.injOn (hsub hy) (hsub hz) (B.symm.injective hyz)
  have hd (y : E) (hy : y ∈ K) : HasFDerivWithinAt φ (fderiv ℝ φ y) K y :=
    ((hφ.contDiffAt (e.open_source.mem_nhds (hsub hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hg' : IntegrableOn (fun y => (f ∘ B) (φ y)) K μ := by
    refine (hg.mono_set (hK.trans inter_subset_right)).congr_fun ?_ hc.measurableSet
    intro y hy
    simp only [φ, Function.comp_apply, B.apply_symm_apply, h y (hsub hy)]
  have hI : IntegrableOn (f ∘ B) (φ '' K) μ := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hc.measurableSet hd hi _).mpr
    exact hg'.continuousOn_smul ((continuousOn_coordinateAbsJacobian B e.open_source he).mono hsub) hc
  have hn : φ '' K ∈ 𝓝 (B.symm (e x)) := by
    rw [show φ = B.symm ∘ e from rfl, image_comp]
    rw [← B.symm.map_nhds_eq]
    exact Filter.image_mem_map (e.image_mem_nhds hx (Metric.closedBall_mem_nhds x hr))
  have hm : IntegrableAtFilter f (𝓝 (e x)) (μ.map B) := by
    have hb : MeasurableEmbedding B := B.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hm := (hb.integrableAtFilter_map_iff (μ := μ) (f := f)
      (l := 𝓝 (B.symm (e x)))).mpr ⟨_, hn, hI⟩
    rwa [B.map_nhds_eq, B.apply_symm_apply] at hm
  have : (μ.map B).IsAddHaarMeasure := B.isAddHaarMeasure_map μ
  obtain ⟨t, ht, hft⟩ := hm
  refine ⟨t, ht, ?_⟩
  rw [isAddLeftInvariant_eq_smul ν (μ.map B), IntegrableOn, restrict_smul]
  exact Integrable.smul_measure_nnreal hft

theorem integrableAtFilter_smooth_coordinates_iff (B : E ≃L[ℝ] F)
    (e : OpenPartialHomeomorph E F) (he : ContDiffOn ℝ ∞ e e.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target) {x : E} (hx : x ∈ e.source)
    {f : F → G} {g : E → G} (h : ∀ y ∈ e.source, f (e y) = g y) :
    IntegrableAtFilter f (𝓝 (e x)) ν ↔ IntegrableAtFilter g (𝓝 x) μ := by
  refine ⟨fun hf => ?_, integrableAtFilter_of_smooth_coordinates μ ν B e he hx h⟩
  have hg := integrableAtFilter_of_smooth_coordinates ν μ B.symm e.symm he'
    (e.map_source hx) (f := g) (fun y hy => by rw [← h _ (e.map_target hy), e.right_inv hy]) hf
  rwa [e.left_inv hx] at hg

omit [NormedSpace ℝ G] [BorelSpace E] [BorelSpace F] in
/-- Integrability near a point of a product for a function constant along the first factor. -/
theorem integrableAtFilter_comp_snd_iff (x : E) (y : F) (g : F → G) :
    IntegrableAtFilter (fun p : E × F => g p.2) (𝓝 (x,y)) (μ.prod ν) ↔
      IntegrableAtFilter g (𝓝 y) ν := by
  constructor
  · rintro ⟨s, hs, hi⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hs
    have hi' := hi.mono_set huv
    rw [IntegrableOn, ← Measure.prod_restrict] at hi'
    exact ⟨v, hv, hi'.of_comp_snd (mt Measure.restrict_eq_zero.mp (measure_pos_of_mem_nhds μ hu).ne')⟩
  · rintro ⟨v, hv, hi⟩
    let u := Metric.closedBall x 1
    have : IsFiniteMeasure (μ.restrict u) := isFiniteMeasure_restrict.mpr
      (isCompact_closedBall x 1).measure_lt_top.ne
    refine ⟨u ×ˢ v, prod_mem_nhds (Metric.closedBall_mem_nhds x one_pos) hv, ?_⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.comp_snd hi _

end Langlands.Analysis
