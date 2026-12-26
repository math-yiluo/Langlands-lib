import Langlands.Stabilization.Descent.DescentParameters
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index

/-! # Openness, finite index and the reverse annihilator of VII.6.6 -/

namespace Langlands.Stabilization.Descent

open scoped RestrictedProduct

universe u v

/-- The topological and finite duality calculation of VII.6.6, given the
local subgroup inclusions, compact representatives and first annihilator. -/
def DescentAnnihilatorStatement : Prop :=
  ∀ (Q : Type u) [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (H : Subgroup Q)
    (V : Type v) [DecidableEq V] (T : V → Type u) [∀ i, CommGroup (T i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, IsTopologicalGroup (T i)]
    (O K : ∀ i, Subgroup (T i)) (S : Finset V)
    (τ : (Πʳ i, [T i, O i]) →* Q),
    (∀ i, IsOpen (O i : Set (T i))) → (∀ i ∈ S, IsOpen (K i : Set (T i))) →
    (∀ U : Subgroup Q, IsOpen (U.comap τ : Set (Πʳ i, [T i, O i])) → IsOpen (U : Set Q)) →
    (∀ i ∈ S, ∀ t ∈ K i, τ (RestrictedProduct.mulSingle O i t) ∈ H) →
    (∀ x : Πʳ i, [T i, O i], (∀ i ∈ S, x i = 1) → (∀ i ∉ S, x i ∈ O i) → τ x ∈ H) →
    (∃ C : Set Q, IsCompact C ∧ ∀ x : Q, ∃ y ∈ C, x / y ∈ H) →
    IsOpen (H : Set Q) ∧ IsClosed (H : Set Q) ∧ H.FiniteIndex ∧
    ∀ (P : Type u) [CommGroup P] (dual : P ≃* (Q →ₜ* ℂˣ)) (P₀ : Subgroup P),
      (∀ z, z ∈ P₀ ↔ H ≤ (dual z).toMonoidHom.ker) →
      (∃! e : P₀ ≃* ((Q ⧸ H) →* ℂˣ), ∀ z (x : Q), e z ↑x = dual z.val x) ∧
      Nat.card P₀ = H.index ∧ (∀ x : Q, x ∈ H ↔ ∀ z ∈ P₀, dual z x = 1)

end Langlands.Stabilization.Descent
