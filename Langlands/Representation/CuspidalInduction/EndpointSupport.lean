import Langlands.Representation.CuspidalInduction.ActualStep
import Langlands.Representation.CuspidalInduction.CarrierPath

/-! The support remains closed at every stage. This uses local
finiteness and the old face identities even away from the top cells. -/
noncomputable section
namespace CuspidalInduction.Stage
open Langlands Filter Topology
open scoped NNReal
universe uk
variable {κ : Type uk} [Field κ]
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {b : ℝ≥0} {l : List ℝ≥0} (E : Stage D π b l)

theorem support_closed : IsClosed (Function.support E.P) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y,hy,face⟩ :=
    ((mem_closure_iff_frequently.mp hx).and_eventually ((D.grid b l).A.near x)).exists
  intro zero
  apply hy
  apply LinearMap.ext
  intro v
  have e := (E.consistent.nest x y face v).1
  rw [zero] at e
  simpa using e.symm

end CuspidalInduction.Stage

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


theorem closed_end (p : D.ReducedBuilding) {Z : Set D.ReducedBuilding}
    {z : D.ReducedBuilding} :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past, z ∈ closure Z →
      (∀ q ∈ Z, seg D p q ⊆ Function.support E.P) → seg D p z ⊆ Function.support E.P := by
  let _ := h.metric
  intro E hz good y hy
  rw [seg_line h] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  let f := fun q => line h p q t
  have lip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro a c
    rw [NNReal.coe_one,one_mul]
    exact (contracting h p a c t ht).trans (mul_le_of_le_one_left dist_nonneg ht.2)
  have sub : Z ⊆ f ⁻¹' Function.support E.P := by
    intro q hq
    apply good q hq
    rw [seg_line h]
    exact ⟨t,ht,rfl⟩
  exact closure_minimal sub (E.support_closed.preimage lip.continuous) hz

theorem close_pair {P Z : Set D.ReducedBuilding} {x z : D.ReducedBuilding} :
    letI := h.metric
    ∀ E : Stage (geometry h) π b past, x ∈ closure P → z ∈ closure Z →
      (∀ p ∈ P, ∀ q ∈ Z, seg D p q ⊆ Function.support E.P) →
      seg D x z ⊆ Function.support E.P := by
  let _ := h.metric
  intro E hx hz good y hy
  have rev := portions h
  refine closed_end h z E hx ?_ (rev.reverse_mem hy)
  exact fun p hp _ hw => closed_end h p E hz (good p hp) (rev.reverse_mem hw)

end CuspidalInduction.RootMotion.Actual
