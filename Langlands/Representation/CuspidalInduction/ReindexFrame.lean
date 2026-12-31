import Langlands.Representation.CuspidalInduction.AxisPassage

/-! Move the left incident index and its old projection by the
specified unipotent transporter fixing the endpoint. -/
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
open Langlands.GroupScheme.RealTorusSpace

variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)] [TotallyDisconnectedSpace (rationalPoints G)]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ (rationalPoints G) V}
     {b s : ℝ≥0} {past : List ℝ≥0}

theorem reindex_frame (C : Frame D (0 :: b :: past)) (u : rationalPoints G) (s : ℝ≥0)
    {x : D.ReducedBuilding} (fx : u • x = x) :
    letI := h.metric
    ∀ (E : Stage (geometry h) π b past) (i : E.cut.incident x),
    C.region = i.val.1.val → C.model h b = i.val.2.val →
    ∃ k : E.cut.incident x, (C.shiftBy u).region = k.val.1.val ∧
      (C.shiftBy u).model h b = k.val.2.val ∧
      (E.cut.pair x s i.val).Moves (E.cut.pair x s k.val) u ∧
      ∀ v, π u (E.cut.R (E.cut.top i.val) v) = E.cut.R (E.cut.top k.val) (π u v) := by
  let _ := h.metric
  let _ := iso_smul h
  intro E i reg model
  have inside : C.chartAt C.a ∈ C.region := cell_inside _ _
  have live := ((geometry h).grid b past).A.at_top (Function.support E.P)
    (show C.region ∈ E.top by rw [reg]; exact i.val.1.property) inside
  have sub : Set.MapsTo (fun y => u • y) C.region (C.shiftBy u).region := by
    rw [C.shift_region]
    exact fun y hy => Set.smul_mem_smul_set hy
  have present : E.P (C.chartAt C.a) ≠ 0 := E.saturated (x := E.base i.val.1)
    (E.base_spec i.val.1).1 (by rw [(E.base_spec i.val.1).2.2,← reg]; exact inside)
  have top : (C.shiftBy u).region ∈ E.top := by
    refine ⟨u • C.chartAt C.a,E.live_translate present u,
      (((geometry h).grid b past).rank u _).trans live.2,?_⟩
    rw [C.shift_region]
    exact (cell_image _ _ _).symm
  have hit : x ∈ closure C.region := by rw [reg]; exact i.property
  have inc := sub.closure (continuous_const_smul u) hit
  change u • x ∈ closure (C.shiftBy u).region at inc
  rw [fx] at inc
  let B := C.shiftBy u
  let j : E.Index := ⟨⟨B.region,top⟩,⟨B.model h b,B,rfl,rfl⟩⟩
  let k : E.cut.incident x := ⟨j,inc⟩
  refine ⟨k,rfl,rfl,?_,?_⟩
  · have m : MovesGroup u (strict h x s) (strict h x s) := by
      simpa only [fx] using conjugate h u x s
    have p : MovesGroup u i.val.2.val.U B.up := by
      rw [← model]; exact C.shift_subgroup u _
    have q : MovesGroup u i.val.2.val.Q B.down := by
      rw [← model]; exact C.shift_subgroup u _
    exact ⟨m,p.inf m,q.inf m⟩
  intro v
  have y : C.chartAt C.a ∈ i.val.1.val := reg ▸ inside
  have z := E.cut.equiv u (C.chartAt C.a) v
  rw [E.cut.constant (E.cut.top i.val) _ y,E.cut.constant (E.cut.top k.val) _ (sub inside)] at z
  exact z.symm

end CuspidalInduction.RootMotion.Actual
