import Langlands.Representation.CuspidalInduction.FramePassage

/-! At an incident top cell, use its chosen chart for the entire
construction. The new cell lies in the closure of the old one. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe uk
variable {κ : Type uk} [Field κ]
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)] [TotallyDisconnectedSpace (rationalPoints G)]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ (rationalPoints G) V}
     {b s : ℝ≥0} {past : List ℝ≥0}

theorem passage (hs : s < b) :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past, E.Passage s := by
  let _ := h.metric
  intro E x _ i
  have present : ∃ C : Frame D (0 :: b :: past), C.region = i.val.1.val ∧ C.model h b = i.val.2.val :=
    i.val.2.property
  obtain ⟨C,eq,e⟩ := present
  have hit : x ∈ closure C.region := by rw [eq]; exact i.property
  change x ∈ closure (cell D (0 :: b :: past) (C.g • D.apartmentMap C.a)) at hit
  rw [cell_closure h (by simp)] at hit
  obtain ⟨y,hy,ey⟩ := hit
  let M := 0 :: s :: b :: past
  have sub : 0 :: b :: past ⊆ M := by
    intro t ht
    simp only [M,List.mem_cons] at ht ⊢
    exact ht.imp_right Or.inr
  obtain ⟨v,hv⟩ := exists_general D (vectorSpan ℝ (facet (cuts D M) y))
  let R : Frame D M := ⟨C.g,y,v,hv⟩
  have I : C.Inside R := ⟨rfl,C.refined_plane h sub hy⟩
  have hx : x ∈ R.points := ⟨y,subset_affineSpan ℝ _ (mem_facet_self _ _),ey⟩
  obtain ⟨S,hb,ha⟩ := subpass h C R I hs x hx E i eq e
  refine ⟨R.up,R.down,S,?_,?_⟩
  · rw [hb]
    exact ⟨C,eq,rfl⟩
  rw [ha]
  exact ⟨R,congrArg (cell D M) ey,rfl⟩

end CuspidalInduction.RootMotion.Actual
