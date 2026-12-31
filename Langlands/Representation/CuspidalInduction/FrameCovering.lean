import Langlands.Representation.CuspidalInduction.FramePlanes

/-! Coverage of an entire top plane by incident cells of the same
rank. Either the old projection is zero there, or the cell itself
provides another index with both prescribed radicals. -/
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

theorem covered (C : Frame D (0 :: b :: past)) :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past,
      C.region ∈ E.top → E.cut.covers C.points C.up C.down := by
  let _ := h.metric
  intro E top z hz
  have ha : C.chartAt C.a ∈ C.region := cell_inside _ _
  have high : grade D (0 :: b :: past) (C.chartAt C.a) = E.dim :=
    (((geometry h).grid b past).A.at_top _ top ha).2
  obtain ⟨B,inc,sub,u,q,rk⟩ := C.full_through h (by simp) z hz
  by_cases zero : E.P (B.chartAt B.a) = 0
  · left
    exact ⟨B.region,sub,inc,fun _ ht => (E.constant (x := B.chartAt B.a) ht).trans zero⟩
  right
  have live : B.region ∈ E.top := ⟨_,zero,rk.trans high,rfl⟩
  let i : E.Index := ⟨⟨B.region,live⟩,⟨B.model h b,B,rfl,rfl⟩⟩
  exact ⟨⟨i,inc⟩,u,q,sub⟩

end CuspidalInduction.RootMotion.Actual
