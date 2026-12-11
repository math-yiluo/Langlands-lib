import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

/-! # Infinitesimal characters of irreducible Harish-Chandra modules -/

namespace Langlands.RealReductive

open Langlands.Archimedean

set_option autoImplicit false

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The centre of the enveloping algebra acts by a character on an irreducible
admissible Harish-Chandra module when the compact adjoint action fixes that centre. -/
def IrreducibleGKInfinitesimalCharacterStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {E : Type w} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ R.maximalCompact E)
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E),
    R.IsGKModule ρ dπ → IsAdmissibleGKModule ρ → IsIrreducibleGKModule ρ dπ →
    (∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint (k : G) z = z) →
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dπ χ

end Langlands.RealReductive
