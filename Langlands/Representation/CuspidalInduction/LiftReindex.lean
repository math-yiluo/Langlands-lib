import Langlands.Representation.CuspidalInduction.LiftPassage
import Langlands.Representation.CuspidalInduction.ReindexFrame

/-! Reindex by a prescribed lift of the unipotent apartment change.
It fixes the endpoint, and the projection is carried by that same lift. -/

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

set_option maxHeartbeats 500000 in
theorem lifted_reindex (C : Frame D (0 :: b :: past)) (u : E) (s : ℝ≥0)
    {x : D.ReducedBuilding} (fx : q u • x = x) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ (A : Stage (upstairs h ext j) π b past) (i : A.cut.incident x),
    C.region = i.val.1.val → FlatLift j (r ≤ b) (C.model h b) i.val.2.val →
    ∃ k : A.cut.incident x, (C.shiftBy (q u)).region = k.val.1.val ∧
      FlatLift j (r ≤ b) ((C.shiftBy (q u)).model h b) k.val.2.val ∧
      (A.cut.pair x s i.val).Moves (A.cut.pair x s k.val) u ∧
      ∀ v, π u (A.cut.R (A.cut.top i.val) v) = A.cut.R (A.cut.top k.val) (π u v) := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ := iso_smul h
  intro A i reg f
  let B := C.shiftBy (q u)
  have inside : C.chartAt C.a ∈ C.region := cell_inside _ _
  have live := ((upstairs h ext j).grid b past).A.at_top (Function.support A.P)
    (show C.region ∈ A.top by rw [reg];exact i.val.1.property) inside
  have sub : Set.MapsTo (fun y => q u • y) C.region B.region := by
    dsimp only [B]
    rw [C.shift_region]
    exact fun _ hy => Set.smul_mem_smul_set hy
  have present : A.P (C.chartAt C.a) ≠ 0 := A.saturated (x := A.base i.val.1)
    (A.base_spec i.val.1).1 (by rw [(A.base_spec i.val.1).2.2,← reg];exact inside)
  have top : B.region ∈ A.top := by
    refine ⟨u • C.chartAt C.a,A.live_translate present u,
      (((upstairs h ext j).grid b past).rank u (C.chartAt C.a)).trans live.2,?_⟩
    dsimp only [B]
    rw [C.shift_region]
    exact (cell_image (D := D) (0 :: b :: past) (C.chartAt C.a) (q u)).symm
  have hit : x ∈ closure C.region := by rw [reg];exact i.property
  have inc := sub.closure (continuous_const_smul (q u)) hit
  change q u • x ∈ closure B.region at inc
  rw [fx] at inc
  obtain ⟨W,w⟩ := frame_lift h ext j B b
  let a : A.Index := ⟨⟨B.region,top⟩,⟨W,B.model h b,⟨B,rfl,rfl⟩,w⟩⟩
  let k : A.cut.incident x := ⟨a,inc⟩
  refine ⟨k,rfl,w,?_,?_⟩
  · have m : MovesGroup u (A.cut.K x s) (A.cut.K x s) :=
      (strict_lift h ext j x s).move (strict_lift h ext j x s)
        (stable_strict h r) (by simpa only [fx] using conjugate h (q u) x s)
    have p := f.pos.move w.pos (stable_strict h r) (e := u) (C.shift_subgroup (q u) _)
    have n := f.neg.move w.neg (stable_strict h r) (e := u) (C.shift_subgroup (q u) _)
    exact ⟨m,p.inf m,n.inf m⟩
  intro v
  have y : C.chartAt C.a ∈ i.val.1.val := reg ▸ inside
  have t : u • C.chartAt C.a ∈ k.val.1.val := sub inside
  have z := A.cut.equiv u (C.chartAt C.a) v
  rw [A.cut.constant (A.cut.top i.val) _ y,A.cut.constant (A.cut.top k.val) _ t] at z
  exact z.symm

end CuspidalInduction.RootMotion.Actual
