import Langlands.Representation.CuspidalInduction.MatchRays
import Langlands.Representation.CuspidalInduction.AxisStages

/-! Build the smaller flat over the full line while keeping the
same old index and the same oriented model. -/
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

theorem axis_pass (C : Frame D (0 :: b :: past)) (B : C.Axis)
    (hs : s < b) (x : D.ReducedBuilding) (hx : B.atTime 0 = x) :
    letI := h.metric
    ∀ (E : Stage (geometry h) π b past) (i : E.cut.incident x),
    C.region = i.val.1.val → C.model h b = i.val.2.val →
      ∃ S : E.cut.SmallerFlat s i B.plus B.minus,
        S.before = C.model h b ∧ S.Z = Set.range B.atTime ∧ S.J = B.mid h s := by
  let _ := h.metric
  intro E i eq e
  have top : C.region ∈ E.top := by rw [eq]; exact i.val.1.property
  have inside : i.val.1.val ⊆ C.points := by rw [← eq]; exact C.contains h (by simp)
  obtain ⟨S,before,after⟩ := CutStep.build_models (A := E.cut) (s := s) (L := C.levi h s) i
    (C.model h b) (B.model h s) (congrArg FlatModel.U e) (congrArg FlatModel.Q e)
    B.sub ⟨0,hx⟩ inside (covered h C E top) (C.model h s).compact (C.nested h hs.le)
    (C.model h s).atPt (B.inner h s) (B.test h s)
  exact ⟨S,before,congrArg FlatModel.pts after,congrArg FlatModel.L after⟩

end CuspidalInduction.RootMotion.Actual
