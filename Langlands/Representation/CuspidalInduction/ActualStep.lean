import Langlands.Representation.CuspidalInduction.ActualPassage
import Langlands.Representation.CuspidalInduction.CutGerms

/-! The cut law now reduces to constructing the endpoint data on
sufficiently short initial segments. Keep the zero-depth exit law
separate. -/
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


def Early :
    letI := h.metric
    Stage (geometry h) π b past → ℝ≥0 → D.ReducedBuilding →
      D.ReducedBuilding → D.ReducedBuilding → Prop := by
  let _ := h.metric
  exact fun E s x z w => ∀ i : E.cut.incident x, ∀ j : E.cut.incident z,
    (∀ p ∈ i.val.1.val, ∀ q ∈ j.val.1.val, seg D p q ⊆ Function.support E.P) →
    ∃ B : E.cut.ThroughLine s w i j, B.left.before ∈
      ((geometry h).grid b past).C.offers (E.cut.region (E.cut.top B.k.val))

theorem step :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past,
    (∀ s, s < b → ∀ x z, x ≠ z →
      ∀ᶠ t : ℝ in 𝓝[>] 0, Early h E s x z (line h x z t)) → E.StepData := by
  let _ := h.metric
  intro E small
  refine ⟨whole h (L := 0 :: b :: past) (by simp),?_,?_,?_,fun _ hs => passage h hs E⟩
  · exact movable h (M := 0 :: b :: past) (s := b) (fun _ ht => ht) (by simp) E
  · intro t _ _
    exact movable h (M := 0 :: t :: b :: past) (s := t)
      (by intro x hx; simp only [List.mem_cons] at hx ⊢; exact hx.imp_right Or.inr) (by simp) E
  intro t ht
  exact first_germs h (L := 0 :: t :: b :: past) (by simp) (Early h E t) (small t ht)

end CuspidalInduction.RootMotion.Actual
