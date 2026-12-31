import Langlands.Representation.CuspidalInduction.LiftSubpass

/-! At each old incident cell, use the finer cell at the specified point,
with the same translated chart. Also build the line version of the passage. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
open CuspidalInduction.Cover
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
open Langlands.GroupScheme.RealTorusSpace

universe v
variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E]
    {q : E →* rationalPoints G} (ext : Extension q)
    {r : ℝ≥0} (j : SectionAt q (fun x => strict h x r))
    {V : Type (max v uk)} [AddCommGroup V] [Module κ V] {π : Representation κ E V}
    {b s : ℝ≥0} {past : List ℝ≥0}

theorem lifted_passage (hs : s < b) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ A : Stage (upstairs h ext j) π b past, A.Passage s := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A x _ i
  obtain ⟨C,eq,f⟩ := frame_of_offer h ext j i.val.2.val i.val.2.property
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
  obtain ⟨W,w⟩ := frame_lift h ext j R s
  have le : R.levi h s ≤ C.subgroup (middle D.i R.v) := Subgroup.map_mono inf_le_left
  obtain ⟨S,old,new⟩ := lifted_subpass h ext j C (R.model h s) hs hx I.maps
    (I.inner h s) (C.nested_domains h r R.v le) (I.test h s) A i W eq f w
  refine ⟨W.U,W.Q,S,?_,?_⟩
  · rw [old]
    exact i.val.2.property
  rw [new]
  exact ⟨R.model h s,⟨R,congrArg (cell D M) ey,rfl⟩,w⟩

theorem lifted_axis (C : Frame D (0 :: b :: past)) (B : C.Axis) (hs : s < b)
    {x : D.ReducedBuilding} (hx : B.atTime 0 = x) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ (A : Stage (upstairs h ext j) π b past) (i : A.cut.incident x),
      C.region = i.val.1.val → FlatLift j (r ≤ b) (C.model h b) i.val.2.val →
      ∃ S : A.cut.SmallerFlat s i (j.above (C.paired h r B.v)) (j.above (C.paired h r (-B.v))),
        S.before = i.val.2.val ∧ S.Z = Set.range B.atTime ∧ Lifts j (r ≤ s) (B.mid h s) S.J := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A i eq f
  obtain ⟨W,w⟩ := model_lift h ext j (B.model h s) (show x ∈ Set.range B.atTime from ⟨0,hx⟩)
    (C.paired h r B.v) (C.paired h r (-B.v))
  have le : B.mid h s ≤ C.subgroup (middle D.i B.v) := Subgroup.map_mono inf_le_left
  have u := w.pos.eq (Lifts.radical j (C.paired h r B.v)) rfl
  have d := w.neg.eq (Lifts.radical j (C.paired h r (-B.v))) rfl
  rw [← u,← d]
  obtain ⟨S,old,new⟩ := lifted_subpass h ext j C (B.model h s) hs ⟨0,hx⟩ B.sub
    (B.inner h s) (C.nested_domains h r B.v le) (B.test h s) A i W eq f w
  refine ⟨S,old,(congrArg FlatModel.pts new).trans w.locus,?_⟩
  change Lifts j (r ≤ s) (B.mid h s) S.afterCut.L
  rw [new]
  exact w.middle

end CuspidalInduction.RootMotion.Actual
