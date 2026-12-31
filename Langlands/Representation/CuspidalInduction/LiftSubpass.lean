import Langlands.Representation.CuspidalInduction.LiftModels
import Langlands.Representation.CuspidalInduction.LiftMovable

/-! A smaller oriented flat on the cover. This form applies to both
a refined plane and a line, with no change of the old model. -/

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

theorem lifted_subpass (C : Frame D (0 :: b :: past)) (Z : FlatModel (fun x => strict h x s))
    (hs : s < b) {x : D.ReducedBuilding} (hx : x ∈ Z.pts) (sub : Z.pts ⊆ C.points)
    (inner : AtPoint Z.L (C.levi h s) C.up C.down)
    (pairs : JoinedPairs (fun y => strict h y r) C.up C.down Z.U Z.Q Z.L)
    (test : ∀ z ∈ Z.pts, let K := strict h z s
                         CompatibleGroups (C.up ⊓ K) (C.down ⊓ K)
                           ((Z.U ⊓ K) ⊔ (C.up ⊓ Z.L)) ((Z.Q ⊓ K) ⊔ (C.down ⊓ Z.L))) :
    letI := h.metric
    letI := MulAction.compHom D.ReducedBuilding q
    ∀ (A : Stage (upstairs h ext j) π b past) (i : A.cut.incident x)
      (W : FlatModel (A.cut.atDepth s)),
    C.region = i.val.1.val → FlatLift j (r ≤ b) (C.model h b) i.val.2.val →
    FlatLift j (r ≤ s) Z W →
    ∃ S : A.cut.SmallerFlat s i W.U W.Q, S.before = i.val.2.val ∧ S.afterCut = W := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : ∀ y, CompactSpace (strict h y s) := fun y =>
    isCompact_iff_compactSpace.mp (h.level.compact y s)
  intro A i W eq f w
  have top : C.region ∈ A.top := by rw [eq]; exact i.val.1.property
  have inside : i.val.1.val ⊆ C.points := by rw [← eq]; exact C.contains h (by simp)
  exact build_lifted (A := A.cut) (s := s) ext
    (fun z => h.level.isOpen z r) ((upstairs h ext j).isOpen x s) (stable_strict h r)
    (fun z => strict_lift h ext j z s) f w (fun a => a.trans hs.le) i rfl rfl sub hx inside
    (lifted_coverage h ext j C A _ f top) (C.model h s).compact (C.nested h hs.le)
    (C.model h s).atPt inner pairs test

end CuspidalInduction.RootMotion.Actual
