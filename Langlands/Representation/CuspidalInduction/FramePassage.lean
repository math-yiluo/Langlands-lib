import Langlands.Representation.CuspidalInduction.BuildModels
import Langlands.Representation.CuspidalInduction.FrameCovering

/-! Construct the SmallerFlat witnesses without assigning a different
old flat at boundary points. The old and new presentations used in
the stage must be exactly the offered ones. -/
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

omit [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)] [TotallyDisconnectedSpace (rationalPoints G)] in
theorem Frame.nested {L : List ℝ≥0} (C : Frame D L) (hs : s ≤ b) : C.levi h b ≤ C.levi h s := by
  have le : (Z h).moyPrasadPlus C.a b ≤ (Z h).moyPrasadPlus C.a s := by
    intro g hg
    obtain ⟨t,ht,mem⟩ := (RootData.strict_mem (Z h) C.a b g).mp hg
    exact (RootData.strict_mem (Z h) C.a s g).mpr ⟨t,hs.trans_lt ht,mem⟩
  unfold levi subgroup
  exact Subgroup.map_mono (inf_le_inf_left (middle D.i C.v) le)

theorem subpass (C : Frame D (0 :: b :: past)) {M : List ℝ≥0} (R : Frame D M)
    (I : C.Inside R) (hs : s < b) (x : D.ReducedBuilding) (hx : x ∈ R.points) :
    letI := h.metric
    ∀ (E : Stage (geometry h) π b past) (i : E.cut.incident x),
    C.region = i.val.1.val → C.model h b = i.val.2.val →
      ∃ S : E.cut.SmallerFlat s i R.up R.down,
        S.before = C.model h b ∧ S.afterCut = R.model h s := by
  let _ := h.metric
  intro E i eq e
  have top : C.region ∈ E.top := by rw [eq]; exact i.val.1.property
  have inside : i.val.1.val ⊆ C.points := by rw [← eq]; exact C.contains h (by simp)
  exact CutStep.build_models (A := E.cut) (s := s) (L := C.levi h s) i
    (C.model h b) (R.model h s) (congrArg FlatModel.U e) (congrArg FlatModel.Q e)
    I.maps hx inside (covered h C E top) (C.model h s).compact (C.nested h hs.le)
    (C.model h s).atPt (I.inner h s) (I.test h s)

end CuspidalInduction.RootMotion.Actual
