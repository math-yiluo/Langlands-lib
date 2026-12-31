import Langlands.Representation.CuspidalInduction.DepthGrids

/-! The affine-span part of Lemma 8.2 for the actual cut strata.
Work in a translated apartment with the top cell and the other
endpoint. A single sufficiently short nonzero parameter suffices. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

open Langlands.GroupScheme.RealTorusSpace
variable {L : List ℝ≥0}
namespace Frame
variable (C B : Frame D L)


open AffineMap

theorem end_in_plane (y : D.Apartment)
    (inward : ∀ᶠ t : ℝ in 𝓝[>] 0, lineMap C.a y t ∈ facet (cuts D L) C.a) :
    y ∈ C.plane := by
  obtain ⟨t,⟨ht,_⟩,hy⟩ := (Patch.small_pos.and inward).exists
  have h0 : C.a ∈ C.plane := subset_affineSpan ℝ _ (mem_facet_self _ _)
  have h1 : lineMap C.a y t ∈ C.plane := subset_affineSpan ℝ _ hy
  have v := lineMap_mem t⁻¹ h0 h1
  rwa [lineMap_lineMap_right,inv_mul_cancel₀ (show (0:ℝ) < t from ht).ne',lineMap_apply_one] at v

theorem end_of_segment (hz : 0 ∈ L) (y : D.Apartment)
    {S : Set D.ReducedBuilding} :
    letI := h.metric
    ∀ (_ : C.region ∈ (strata h hz).top S),
      seg D (C.chartAt C.a) (C.chartAt y) ⊆ S → y ∈ C.plane := by
  let _ := h.metric
  intro top hit
  let p := C.chartAt C.a
  let q := C.chartAt y
  have hp : p ∈ C.region := cell_inside _ _
  have near := (strata h hz).near_top S (((strata h hz).at_top S top hp).2)
  have lim : Tendsto (line h p q) (𝓝[>] 0) (𝓝 p) := by
    have a := ((portions h).cont p q 0 (Set.left_mem_Icc.mpr zero_le_one)).tendsto
    rw [(portions h).start] at a
    refine a.mono_left ?_
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Patch.small_pos.mono fun _ e => Set.Ioo_subset_Icc_self e))
  apply C.end_in_plane
  filter_upwards [Patch.small_pos,lim.eventually near] with t ht ht'
  have i : t ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have inCell : line h p q t ∈ C.region := ht' (hit (by
    rw [seg_line h]
    exact ⟨t,i,rfl⟩))
  apply C.recover h hz
  rw [show C.chartAt (lineMap C.a y t) = line h p q t from (formula h _ _ _ _ i).symm]
  exact inCell

end Frame
end CuspidalInduction.RootMotion.Actual
