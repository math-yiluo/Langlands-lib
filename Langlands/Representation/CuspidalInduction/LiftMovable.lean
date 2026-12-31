import Langlands.Representation.CuspidalInduction.LiftOffers

/-! Movement and coverage on an arbitrary lifted stage. The entire
radical is split, including below the starting depth. -/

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

theorem lifted_movable {M : List ℝ≥0} (sub : 0 :: b :: past ⊆ M) (sm : s ∈ M) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ A : Stage (upstairs h ext j) π b past,
      A.cut.Movable A.weak ((upstairs h ext j).grid b past).A
        (strata h (L := M) (sub (by simp))) s := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A x same i hx
  obtain ⟨C,eq,f⟩ := frame_of_offer h ext j i.2.val i.2.property
  have mem : x ∈ C.region := by rw [eq];exact hx
  obtain ⟨p,n⟩ := C.quiet h (by simp) sub sm mem same
  have lev := strict_lift h ext j x s
  have proj : ∀ e ∈ A.weak.J x s, q e ∈ weak h x s :=
    fun e he => ((closed_mem (geometry h).toDepth j x s e).mp he).1
  exact ⟨⟨x,rfl,fun e he => f.pos.enter lev he.1 (p ⟨f.pos.proj he.1,proj e he.2⟩)⟩,
    x,rfl,fun e he => f.neg.enter lev he.1 (n ⟨f.neg.proj he.1,proj e he.2⟩)⟩

theorem lifted_coverage (C : Frame D (0 :: b :: past)) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ (A : Stage (upstairs h ext j) π b past) (R : FlatModel (A.cut.atDepth b)),
    FlatLift j (r ≤ b) (C.model h b) R → C.region ∈ A.top → A.cut.covers C.points R.U R.Q := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A R f top z hz
  have ha : C.chartAt C.a ∈ C.region := cell_inside _ _
  have high : grade D (0 :: b :: past) (C.chartAt C.a) = A.dim :=
    (((upstairs h ext j).grid b past).A.at_top _ top ha).2
  obtain ⟨B,inc,sub,u,n,rk⟩ := C.full_through h (by simp) z hz
  by_cases zero : A.P (B.chartAt B.a) = 0
  · left
    exact ⟨B.region,sub,inc,fun _ ht => (A.constant (x := B.chartAt B.a) ht).trans zero⟩
  right
  have live : B.region ∈ A.top := ⟨_,zero,rk.trans high,rfl⟩
  obtain ⟨W,w⟩ := frame_lift h ext j B b
  let i : A.Index := ⟨⟨B.region,live⟩,⟨W,B.model h b,⟨B,rfl,rfl⟩,w⟩⟩
  exact ⟨⟨i,inc⟩,w.pos.eq f.pos u,w.neg.eq f.neg n,sub⟩

end CuspidalInduction.RootMotion.Actual
