import Langlands.Representation.CuspidalInduction.CutMovable
import Langlands.Representation.CuspidalInduction.SignFlat

/-! A cell of full rank in the old plane carries the same generic
direction. The plane of any incident, more refined cell lies inside
that plane. -/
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

theorem rank_from_plane {a : D.Apartment}
    (eq : affineSpan ℝ (facet (cuts D L) a) = C.plane) :
    vectorSpan ℝ (facet (cuts D L) a) = vectorSpan ℝ (facet (cuts D L) C.a) := by
  unfold plane at eq
  rw [← direction_affineSpan,← direction_affineSpan,eq]

theorem full_through (hz : 0 ∈ L) :
    letI := h.metric
    ∀ z ∈ C.points, ∃ B : Frame D L, z ∈ closure B.region ∧ B.region ⊆ C.points ∧
      B.up = C.up ∧ B.down = C.down ∧ grade D L (B.chartAt B.a) = grade D L (C.chartAt C.a) := by
  let _ := h.metric
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨a,ha,e⟩ := CutSpace.full_through (x := C.a) (cut_near h L) hy
  have v := C.rank_from_plane e
  let B : Frame D L := ⟨C.g,a,C.v,by rw [v]; exact C.general⟩
  refine ⟨B,?_,?_,rfl,rfl,?_⟩
  · change C.chartAt y ∈ closure (cell D L (C.g • D.apartmentMap a))
    rw [cell_closure h hz]
    exact ⟨y,ha,rfl⟩
  · rw [B.coordinates h hz]
    have sub : facet (cuts D L) a ⊆ C.plane := by
      intro z hza
      change z ∈ affineSpan ℝ (facet (cuts D L) C.a)
      rw [← e]
      exact subset_affineSpan ℝ _ hza
    exact Set.image_mono sub
  change grade D L (C.g • D.apartmentMap a) = grade D L (C.g • D.apartmentMap C.a)
  rw [grade_chart h hz,grade_chart h hz,CutSpace.rank,CutSpace.rank,v]

include h in
theorem refined_plane {M : List ℝ≥0} (sub : L ⊆ M)
    {y : D.Apartment} (hy : y ∈ facetClosure (cuts D L) C.a) :
    affineSpan ℝ (facet (cuts D M) y) ≤ C.plane := by
  have le : facet (cuts D M) y ⊆ facet (cuts D L) y :=
    fun _ hz f hf => hz f (cuts_mono sub hf)
  apply le_trans (affineSpan_mono ℝ le)
  apply CutSpace.plane_le (cut_near h L C.a)
  intro ψ hψ e
  exact sign_eq_zero_iff.mp ((hy ψ hψ).elim id (fun v => v.trans (sign_eq_zero_iff.mpr e)))

end Frame
end CuspidalInduction.RootMotion.Actual
