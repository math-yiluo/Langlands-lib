import Langlands.Representation.RealReductive.CharacterGenerationStatement

/-! # Restricting basic generation to the prescribed central character -/

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The irreducible expansion in the generation theorem can be taken in the
full central character of the given Hilbert representation. -/
def CentralCharacterExpansionReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  CharacterGenerationStatement.{u,v,w} R → R.IsConnectedRealPoints →
  ∀ (ωZ : Subgroup.center G →* ℂˣ)
    (π : HilbertRepresentation.{v, max v w} G),
    π.IsIrreducible → IsAdmissibleLC π.action R.maximalCompact →
    HasCentralCharacter R (linearRepresentation π.action) ωZ →
    ∃ (n : ℕ) (a : Fin n → ℤ) (P : Fin n → ParabolicPair R)
      (δ : ∀ j, HilbertRepresentation.{v, w} (P j).zeroLeviSubgroup)
      (ν : ∀ j, (P j).ComplexDual) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ)
      (X : FiniteLengthHarishChandraModule.{u, v, max v w} R)
      (Y : Fin n → FiniteLengthHarishChandraModule.{u, v, max v w} R),
      let πj := fun j => (P j).normalizedInduction (δ j) (ν j)
      X.val.IsOfHilbertRepresentation π ∧ X.val.HasInfinitesimalCharacter ξ ∧
      (∀ j, (P j).IsBasicData (δ j) (ν j) ∧ (Y j).val.IsOfHilbertRepresentation (πj j) ∧
        (Y j).val.HasInfinitesimalCharacter ξ ∧
        HasCentralCharacter R (linearRepresentation (πj j).action) ωZ) ∧
      grothendieckGroup.ofObject R X = (∑ j, a j • grothendieckGroup.ofObject R (Y j))

end Langlands.RealReductive
