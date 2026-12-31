import Langlands.Representation.CuspidalInduction.NestedDomains

/-! On lifted grids an offer is exactly a lift of a translated frame.
The incoming and outgoing subgroups are canonical radical lifts. -/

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
variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q)
    {r : ℝ≥0} (j : SectionAt q (fun x => strict h x r))
    {V : Type (max v uk)} [AddCommGroup V] [Module κ V] {π : Representation κ E V}
    {b s : ℝ≥0} {past : List ℝ≥0}


theorem strict_lift (x : D.ReducedBuilding) (s : ℝ≥0) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    Lifts j (r ≤ s) (strict h x s) ((upstairs h ext j).K x s) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  exact Lifts.atLevel (geometry h).toDepth j ext.onto x s

theorem frame_of_offer {c : Set D.ReducedBuilding} :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ R ∈ ((upstairs h ext j).grid b past).C.offers c,
      ∃ C : Frame D (0 :: b :: past), C.region = c ∧ FlatLift j (r ≤ b) (C.model h b) R := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  rintro R ⟨F,hf,lt⟩
  obtain ⟨C,eq,rfl⟩ := (show ∃ C : Frame D (0 :: b :: past), C.region = c ∧ C.model h b = F from hf)
  exact ⟨C,eq,lt⟩

theorem model_lift {s : ℝ≥0} (F : FlatModel (fun x => strict h x s))
    {x : D.ReducedBuilding} (hx : x ∈ F.pts)
    (pos : SectionAt.Paired (fun x => strict h x r) F.U)
    (neg : SectionAt.Paired (fun x => strict h x r) F.Q) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∃ R : FlatModel (fun y => (upstairs h ext j).K y s), FlatLift j (r ≤ s) F R := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup _ G
  let _ : ∀ y, CompactSpace (strict h y s) := fun y =>
    isCompact_iff_compactSpace.mp (h.level.compact y s)
  exact lift_flat (fun y => h.level.isOpen y r) (stable_strict h r)
    (fun y => strict_lift h ext j y s) ext
    (fun y => (upstairs h ext j).isOpen y s) hx pos neg

theorem frame_lift {L : List ℝ≥0} (C : Frame D L) (s : ℝ≥0) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∃ R : FlatModel (fun y => (upstairs h ext j).K y s), FlatLift j (r ≤ s) (C.model h s) R :=
  model_lift h ext j (C.model h s)
    (show C.chartAt C.a ∈ C.points from ⟨_,subset_affineSpan ℝ _ (mem_facet_self _ _),rfl⟩)
    (C.paired h r C.v) (C.paired h r (-C.v))

end CuspidalInduction.RootMotion.Actual
