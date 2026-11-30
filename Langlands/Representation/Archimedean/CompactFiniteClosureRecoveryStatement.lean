import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.FiniteVectors

/-! # Recovery of an admissible compact-finite module from its closure -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

universe uK uU uE

/-- Let a compact group `K` and a compact group `U` act by commuting isometries with
continuous orbits on a Hilbert space. Let `M` be a subspace stable under both actions
whose vectors are `K`-finite and have open stabilizers in `U`, and suppose that for
every continuous matrix representation `τ` of `K` the `τ`-equivariant tuples of
`U`-fixed vectors of `M` lie in a finite-dimensional space. Then every `U`-fixed
`K`-finite vector in the closure of `M` belongs to `M`. -/
def CompactFiniteClosureRecoveryStatement : Prop :=
  ∀ {K : Type uK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [SecondCountableTopology K]
    {U : Type uU} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [SecondCountableTopology U]
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : K →* (E →L[ℂ] E)) (ρ : U →* (E →L[ℂ] E)),
    (∀ k x, ‖π k x‖ = ‖x‖) → (∀ x : E, Continuous fun k => π k x) →
    (∀ u x, ‖ρ u x‖ = ‖x‖) → (∀ x : E, Continuous fun u => ρ u x) →
    (∀ k u x, π k (ρ u x) = ρ u (π k x)) →
    ∀ M : Submodule ℂ E,
      (∀ k, ∀ x ∈ M, π k x ∈ M) → (∀ u, ∀ x ∈ M, ρ u x ∈ M) →
      (∀ x ∈ M, FiniteVectors.IsFiniteVector (linearRepresentation π) x) →
      (∀ x ∈ M, ∃ S : Subgroup U, IsOpen (S : Set U) ∧ ∀ s ∈ S, ρ s x = x) →
      (∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
        ∃ A : Submodule ℂ (Fin d → E), FiniteDimensional ℂ A ∧
          ∀ y : Fin d → E, (∀ i, y i ∈ M) → (∀ u i, ρ u (y i) = y i) →
            (∀ k i, π k (y i) = ∑ j, τ k j i • y j) → y ∈ A) →
      ∀ x ∈ M.topologicalClosure, (∀ u, ρ u x = x) →
        FiniteVectors.IsFiniteVector (linearRepresentation π) x → x ∈ M

end Langlands.Archimedean
