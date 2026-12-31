import Langlands.Representation.CuspidalInduction.LiftOffers
import Langlands.Representation.CuspidalInduction.LiftDirection
import Langlands.Representation.CuspidalInduction.FrameDirection

/-! The two parahoric pairs at an adjacent step on a lifted plane. -/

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

namespace Frame
variable {L : List ℝ≥0} (C : Frame D L)

theorem upstairs_direction {y z : D.Apartment} {w : TranslationSpace D.i}
    (hy : y ∈ C.plane) (_hz : z ∈ C.plane) (hw : w ∈ C.plane.direction)
    (p : Slice.Step (Z h) s w y z) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ R : FlatModel (fun a => (upstairs h ext j).K a s),
    FlatLift j (r ≤ s) (C.model h s) R →
    ∀ (hx : C.chartAt y ∈ R.pts) (ht : C.chartAt z ∈ R.pts),
      Nonempty (R.Direction hx ht (j.above (C.paired h r w)) (j.above (C.paired h r (-w)))) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : ∀ x, CompactSpace (strict h x s) := fun x =>
    isCompact_iff_compactSpace.mp (h.level.compact x s)
  intro R f hx ht
  let B : C.Axis := ⟨y,w,hy,hw⟩
  have h0 : C.chartAt y ∈ Set.range B.atTime := ⟨0,B.origin⟩
  have g := ((C.move _).inf (C.on_chart h s y)).mono ((C.move _).inf (C.on_chart h s z)) p.grow
  have d := ((C.move _).inf (C.on_chart h s z)).mono ((C.move _).inf (C.on_chart h s y)) p.shrink
  have le : B.mid h s ≤ C.subgroup (middle D.i w) := Subgroup.map_mono inf_le_left
  exact lift_direction ext
    (fun a => h.level.isOpen a r) ((upstairs h ext j).isOpen _ s) (stable_strict h r)
    (strict_lift h ext j _ s) (strict_lift h ext j _ s) f hx ht
    (Lifts.radical j (C.paired h r w)) (Lifts.radical j (C.paired h r (-w)))
    (C.paired h r w) (C.paired h r (-w)) (C.nested_domains h r w le)
    (B.model h s).compact (B.inner h s) (B.point h s _ h0) (B.terminal h p)
    (B.test h s _ h0) (B.terminal_test h p) g d

end Frame
end CuspidalInduction.RootMotion.Actual
