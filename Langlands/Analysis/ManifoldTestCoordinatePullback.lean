import Langlands.Analysis.ManifoldDistributionLocalCoordinates

/-! # Pullback of manifold tests supported in a smooth chart -/

noncomputable section

open Function Set Langlands.Analysis
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false

namespace Langlands.Analysis.ManifoldTestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [NormedSpace ℝ F] [I.Boundaryless] in
private theorem tsupport_localCoordinatesPullback_subset (e : OpenPartialHomeomorph F M)
    (f : ManifoldTestFunction I M) (hf : tsupport (f : M → ℂ) ⊆ e.target) :
    tsupport (e.source.indicator ((f : M → ℂ) ∘ e)) ⊆ e.symm '' tsupport (f : M → ℂ) := by
  have hK : IsCompact (e.symm '' tsupport (f : M → ℂ)) :=
    f.hasCompactSupport.image_of_continuousOn (e.symm.continuousOn.mono hf)
  apply closure_minimal _ hK.isClosed
  intro p hp
  have hs : p ∈ e.source := by
    by_contra hn
    exact hp (indicator_of_notMem hn _)
  have hval : f.val (e p) ≠ 0 := by
    simpa only [mem_support, indicator_of_mem hs, comp_apply] using hp
  exact ⟨e p, subset_tsupport _ hval, e.left_inv hs⟩

/-- Pull back a test supported in the chart image and extend it by zero. -/
def localCoordinatesPullback (x : M) (e : OpenPartialHomeomorph F M)
    (hx : e.target ⊆ (extChartAt I x).source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (f : ManifoldTestFunction I M) (hf : tsupport (f : M → ℂ) ⊆ e.target) :
    𝓓(localCoordinateDomain I x e, ℂ) := by
  let u := e.source.indicator ((f : M → ℂ) ∘ e)
  have hu := tsupport_localCoordinatesPullback_subset I e f hf
  have hK : IsCompact (e.symm '' tsupport (f : M → ℂ)) :=
    f.hasCompactSupport.image_of_continuousOn (e.symm.continuousOn.mono hf)
  have hsrc : e.symm '' tsupport (f : M → ℂ) ⊆ e.source := by
    rintro p ⟨q, hq, rfl⟩
    exact e.map_target (hf hq)
  refine ⟨u, contDiff_iff_contDiffAt.mpr ?_,
    hK.of_isClosed_subset (isClosed_tsupport u) hu, ?_⟩
  · intro p
    by_cases hp : p ∈ e.source
    · have hcont : ContDiffOn ℝ ∞ ((f : M → ℂ) ∘ e) e.source :=
        contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn he)
      refine (hcont.contDiffAt (e.open_source.mem_nhds hp)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      exact indicator_of_mem hq _
    · have hnot : p ∈ (tsupport u)ᶜ := fun h ↦ hp (hsrc (hu h))
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
  · rw [coe_localCoordinateDomain_eq_source I x e hx]
    exact hu.trans hsrc

theorem localCoordinatesPullback_apply_of_mem (x : M) (e : OpenPartialHomeomorph F M)
    (hx : e.target ⊆ (extChartAt I x).source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (f : ManifoldTestFunction I M) (hf : tsupport (f : M → ℂ) ⊆ e.target)
    {p : F} (hp : p ∈ e.source) :
    localCoordinatesPullback I x e hx he f hf p = f.val (e p) :=
  indicator_of_mem hp _

theorem tsupport_localCoordinatesPullback (x : M) (e : OpenPartialHomeomorph F M)
    (hx : e.target ⊆ (extChartAt I x).source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (f : ManifoldTestFunction I M) (hf : tsupport (f : M → ℂ) ⊆ e.target) :
    tsupport (localCoordinatesPullback I x e hx he f hf : F → ℂ) ⊆
      e.symm '' tsupport (f : M → ℂ) :=
  tsupport_localCoordinatesPullback_subset I e f hf

variable [T2Space M] [IsManifold I ∞ M]

/-- Coordinate extension reconstructs the original manifold test. -/
theorem ofLocalCoordinates_localCoordinatesPullback (x : M) (e : OpenPartialHomeomorph F M)
    (hx : e.target ⊆ (extChartAt I x).source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (f : ManifoldTestFunction I M) (hf : tsupport (f : M → ℂ) ⊆ e.target) :
    ofLocalCoordinates I x e hs (localCoordinatesPullback I x e hx he f hf) = f := by
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ e.target
  · rw [ofLocalCoordinates_apply_of_mem I x e hx hs _ hp]
    change e.source.indicator ((f : M → ℂ) ∘ e) (e.symm p) = f.val p
    rw [indicator_of_mem (e.map_target hp), comp_apply, e.right_inv hp]
  · rw [ofLocalCoordinates_apply_of_notMem I x e hs _ hp,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hf h))]

end Langlands.Analysis.ManifoldTestFunction
