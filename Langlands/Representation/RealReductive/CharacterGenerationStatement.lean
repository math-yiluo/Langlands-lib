import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InnerType

/-!
# Generation by fine basic representations

The classes of fine basic representations span the finite-length
Grothendieck group. For each irreducible class the expansion is in a
single infinitesimal character.
-/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Fine basic Harish-Chandra modules generate the Grothendieck group, and each
irreducible module has an integral expansion at its own infinitesimal character. -/
def CharacterGenerationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  let IsFineBasicModule := fun (X : FiniteLengthHarishChandraModule.{u, v, max v w} R) =>
    ∃ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual),
      P.IsFineBasicData δ ν ∧ X.val.IsOfHilbertRepresentation (P.normalizedInduction δ ν)
  Submodule.span ℤ ((grothendieckGroup.ofObject R) '' {X | IsFineBasicModule X}) = ⊤ ∧
  ∀ X : FiniteLengthHarishChandraModule.{u, v, max v w} R, X.val.IsIrreducible →
    ∃ (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) (n : ℕ) (a : Fin n → ℤ)
      (Y : Fin n → FiniteLengthHarishChandraModule.{u, v, max v w} R),
      X.val.HasInfinitesimalCharacter ξ ∧
      (∀ j, IsFineBasicModule (Y j) ∧ (Y j).val.HasInfinitesimalCharacter ξ) ∧
      grothendieckGroup.ofObject R X = ∑ j, a j • grothendieckGroup.ofObject R (Y j)

end Langlands.RealReductive
