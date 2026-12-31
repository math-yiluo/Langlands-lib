import Langlands.Representation.CuspidalInduction.Regional
/-! Top-dimensional support forces a terminal point to lie in
the affine span. The open carrier need not contain either vertex of
the original geodesic. -/
noncomputable section
namespace CuspidalInduction.Patches
open Langlands.Topology.Polyhedral Filter Topology AffineMap
universe u v w a
variable {X : Type u} [PartialOrder X] {T : Type v} [TopologicalSpace T] [T2Space T]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {cell : T → X} {line : T → T → ℝ → T}
    (A : Patches cell line E) (whole : A.Whole) (cont : ∀ M ∈ A.pieces, ContinuousOn M.f M.K.support)
    (fin : FiniteCells cell)

theorem span_of_support (M : OldPatch cell line E) (hM : M ∈ A.pieces)
    (B : M.K.Face) {x z : E} (hx : x ∈ B.region) (hz : z ∈ M.K.support)
    {S : Set T} (maximal : B.dim = (A.strata whole cont fin).dim S)
    (support : alongSegment line (M.f x) (M.f z) ⊆ S) :
    z ∈ affineSpan ℝ B.val := by
  let L := A.strata whole cont fin
  have eq : L.grade (M.f x) = L.dim S := by
    change A.rank (cell (M.f x)) = _
    rw [M.cells B x hx,A.rank_eq M hM B]
    exact maximal
  have hs := B.subset_support (B.region_subset hx)
  have tend : Tendsto (fun r : ℝ => M.f (lineMap x z r)) (𝓝[>] 0) (𝓝 (M.f x)) := by
    apply (cont M hM x hs).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Patch.small_pos.mono fun r h =>
      M.convex.segment_subset hs hz (lineMap_mem_segment ℝ x z ⟨h.1.le,h.2.le⟩)⟩
    simpa only [lineMap_apply_zero] using
      ((lineMap_continuous (p := x) (q := z)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  apply end_in_span (B.region_subset hx)
  filter_upwards [tend.eventually (L.near_top S eq),Patch.small_pos] with r h hr
  have hi : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2.le⟩
  have inside := M.convex.segment_subset hs hz (lineMap_mem_segment ℝ x z hi)
  obtain ⟨C,hC⟩ := Complex.mem_support.mp inside
  have e : cell (M.f (lineMap x z r)) = cell (M.f x) :=
    h (support ⟨r,hi,(M.straight _ hs _ hz r hi).symm⟩)
  rw [M.cells C _ hC,M.cells B x hx] at e
  exact M.label.injective e ▸ C.region_subset hC

end CuspidalInduction.Patches
