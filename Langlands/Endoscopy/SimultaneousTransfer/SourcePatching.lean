import Langlands.Endoscopy.SimultaneousTransfer.SourceCutoff
import Mathlib.Topology.InductiveDimension.Classes

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v z
universe v'
/-- Glue evaluations using cutoffs indexed by clopens in the parameter space. -/
theorem glueEvaluations {T : Type z} [TopologicalSpace T] [ZeroDimensionalSpace T]
    {I : Type v} {E : Type v'} [AddCommGroup E] [Module ℂ E]
    (label : I → T) (ev : I → E →ₗ[ℂ] ℂ)
    (cut : ∀ {U : Set T}, IsClopen U → E → E)
    (cut_eval : ∀ {U : Set T} (h : IsClopen U) (x : E) (i : I) [Decidable (label i ∈ U)],
      ev i (cut h x) = if label i ∈ U then ev i x else 0)
    (b : I → ℂ) (support : ∃ K : Set T, IsCompact K ∧ ∀ i, b i ≠ 0 → label i ∈ K)
    (germs : ∀ a : T, ∃ V : Set T, a ∈ V ∧ IsOpen V ∧ ∃ x : E,
      ∀ i, label i ∈ V → ev i x = b i) : ∃ x, ∀ i, ev i x = b i := by
  classical
  obtain ⟨K, hc, bound⟩ := support
  choose V hm ho x hx using germs
  choose U hu ha sub using fun a => exists_isClopen_mem_of_isOpen (ho a) (hm a)
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U (fun a => (hu a).isOpen)
    (fun a _ => Set.mem_iUnion.mpr ⟨a, ha a⟩)
  have partialSolution (t : Finset T) : ∃ y : E, ∀ i,
      ev i y = if ∃ a ∈ t, label i ∈ U a then b i else 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, fun i => by simp⟩
    | @insert a t _ ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨cut (hu a) (x a - y) + y, fun i => ?_⟩
      rw [map_add, cut_eval, map_sub]
      by_cases h : label i ∈ U a
      · rw [ite_eq_left h, sub_add_cancel,
          hx a i (sub a h), ite_eq_left ⟨a, Finset.mem_insert_self a t, h⟩]
      · rw [ite_eq_right h, zero_add]
        simpa only [Finset.exists_mem_insert, h, false_or] using hy i
  obtain ⟨y, hy⟩ := partialSolution s
  refine ⟨y, fun i => ?_⟩
  rw [hy i]
  split
  · rfl
  · next hn =>
    by_contra h
    obtain ⟨a, h⟩ := Set.mem_iUnion.mp (hs (bound i (Ne.symm h)))
    obtain ⟨ha, hm⟩ := Set.mem_iUnion.mp h
    exact hn ⟨a, ha, hm⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (α : G ≅ G)

/-- A continuous parameter constant on rational twisted conjugacy classes. -/
structure OrbitParameter (T : Type z) [TopologicalSpace T] where
  value : rationalPoints G → T
  continuous : Continuous value
  invariant : ∀ g p, value ((rationalTwist α).conj g p) = value p

namespace OrbitParameter
variable {α} {T : Type z} [TopologicalSpace T] (C : OrbitParameter α T)

omit [LocallyOfFiniteType G.X.hom] in
def pull {U : Set T} (h : IsClopen U) : OrbitCut (rationalTwist α) where
  carrier := C.value ⁻¹' U
  clopen := h.preimage C.continuous
  saturated := by intro g p; simp only [Set.mem_preimage, C.invariant]

variable [IsAffineHom G.X.hom] {D : Source α} (d : D.Converges)

theorem support (x : (D.tests d).Q) : ∃ K : Set T, IsCompact K ∧
    ∀ i : Regular α, (D.tests d).eval i x ≠ 0 → C.value i.val ∈ K := by
  obtain ⟨f, rfl⟩ := (D.tests d).kernel.mkQ_surjective x
  let g : SchwartzBruhat (rationalPoints G) := f
  refine ⟨C.value '' tsupport (g : rationalPoints G → ℂ), g.hasCompactSupport.image C.continuous, ?_⟩
  intro i ne
  by_contra hn
  have hz : weightedOrbit (rationalTwist α) i.val (D.le i) D.ω g = 0 := by
    unfold weightedOrbit
    split
    · funext t
      induction t using Quotient.inductionOn with
      | _ a =>
        rw [descend_mk]
        have he : g ((rationalTwist α).conj a i.val) = 0 := by
          by_contra h
          exact hn ⟨_, subset_tsupport _ h, C.invariant a i.val⟩
        rw [he, mul_zero]
        rfl
    · rfl
  apply ne
  change sqrtDiscriminant α i.val * orbital (rationalTwist α) i.val (D.le i) (D.neutral i) D.ω g = 0
  simp [orbital, hz]

/-- Glue prescribed evaluations, allowing arbitrary repetitions of points and
without imposing equations elsewhere on the regular locus. -/
theorem glue [ZeroDimensionalSpace T] {I : Type v} (point : I → Regular α) (b : I → ℂ)
    (support : ∃ K : Set T, IsCompact K ∧ ∀ i, b i ≠ 0 → C.value (point i).val ∈ K)
    (germs : ∀ a : T, ∃ V : Set T, a ∈ V ∧ IsOpen V ∧ ∃ x : (D.tests d).Q,
      ∀ i, C.value (point i).val ∈ V → (D.tests d).eval (point i) x = b i) :
    ∃ x : (D.tests d).Q, ∀ i, (D.tests d).eval (point i) x = b i := by
  classical
  refine glueEvaluations (fun i => C.value (point i).val) (fun i => (D.tests d).eval (point i))
    (fun {_} h x => (C.pull h).project d x) ?_ b support germs
  intro U h x i dec
  let _ : Decidable ((point i).val ∈ (C.pull h).carrier) := dec
  exact (C.pull h).eval d (point i) x

end OrbitParameter
end Langlands.Endoscopy.SimultaneousTransfer
