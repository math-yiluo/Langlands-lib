import Langlands.Representation.CuspidalInduction.LiftFrameStep
import Langlands.Representation.CuspidalInduction.LiftRoute
import Langlands.Representation.CuspidalInduction.WalkGeometry

/-! Lift the cofinal walk through a maximal plane. Both its axial and
normal comparisons use the middle group at the initial sample. -/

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
open CutSpace
variable {L : List ℝ≥0} (C : Frame D L) {d : TranslationSpace D.i}

theorem lifted_walk (W : Walk (cuts D L) C.a d) (hz : 0 ∈ L)
    (hd : d ∈ C.plane.direction) {p : D.ReducedBuilding} (hp : p ∈ C.region)
    {S : Set D.ReducedBuilding} (inv : ∀ g : rationalPoints G, ∀ t ∈ S, g • t ∈ S) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    CutSpace.rank (cuts D L) C.a = (strata h hz).dim S →
    ∀ R : FlatModel (fun x => (upstairs h ext j).K x 0),
      FlatLift j (r ≤ 0) (C.model h 0) R →
      ∃ B : R.Route p (j.above (C.paired h r d)) (j.above (C.paired h r (-d))),
        B.Geometry (seg D) S := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro rank R f
  let A := C.route h W hz hd hp
  let n := fun i => j.above (C.paired h r (W.normal i))
  let m := fun i => j.above (C.paired h r (-(W.normal i)))
  have inside : ∀ i, A.pt i ∈ R.pts := fun i => f.locus.symm ▸ A.inside i
  refine lift_route (R := R) (stable_strict h r) (fun z => strict_lift h ext j z 0)
    (Lifts.radical j (C.paired h r d)) A n m
    (fun i => Lifts.radical j (C.paired h r (W.normal i)))
    (fun i => Lifts.radical j (C.paired h r (-(W.normal i))))
    inside ?_ ?_ (C.geometry_route h W hz hd hp inv rank)
  · intro i
    exact C.upstairs_direction h ext j (C.coord_in W i) (C.coord_in W (i+1)) hd
      (Slice.linear_step h.data 0 W.a d (W.mono.monotone (Nat.le_succ i))) R f _ _
  intro i
  exact C.upstairs_direction h ext j (C.coord_in W i) (C.coord_in W (i+1))
    (C.normal_dir W i) (C.next_step h W hz i) R f _ _

end Frame
end CuspidalInduction.RootMotion.Actual
