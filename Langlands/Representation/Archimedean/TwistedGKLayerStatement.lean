import Langlands.Representation.Archimedean.GKCompositionSeries

/-! # Minimal twisted Harish-Chandra layers -/

set_option autoImplicit false

namespace Langlands.Archimedean

universe uK uL uV

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a nonzero module with the descending chain condition, if an involution permutes the
jointly invariant subspaces and preserves no proper nonzero one, then the module is simple
or the direct sum of two invariant subspaces exchanged by the involution. -/
def TwistedGKLayerStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (I : V →ₗ[ℂ] V),
    (∀ x, I (I x) = x) →
    (∀ W : GKStableSubspaces ρ π, IsGKSubmodule ρ π (W.val.map I)) →
    WellFoundedLT (GKStableSubspaces ρ π) →
    (∀ W : GKStableSubspaces ρ π, W.val.map I ≤ W.val → W = ⊥ ∨ W = ⊤) →
    IsIrreducibleGKModule ρ π ∨
      ∃ U : GKStableSubspaces ρ π, IsCompl U.val (U.val.map I)

end Langlands.Archimedean
