import Langlands.Representation.RealReductive.CharacterGenerationStatement
import Langlands.Representation.RealReductive.GKCompositionClassStatement
import Langlands.Representation.RealReductive.LanglandsSubquotientBoundStatement

/-! # Reduction of integral generation to standard modules and composition classes -/

set_option autoImplicit false

namespace Langlands.RealReductive
open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Given the composition class formula and strict parameter bound, any family
containing the standard modules generates integrally, even at fixed character. -/
def CharacterGenerationReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  GKCompositionClassStatement.{u,v,max v w} R →
  LanglandsSubquotientBoundStatement.{u,v,w} R → R.IsInnerType →
  ∀ S : FiniteLengthHarishChandraModule.{u,v,max v w} R → Prop,
  (∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual), IsLanglandsData P σ ν →
    let X := hilbertGKModule R (P.normalizedInduction σ ν)
    ∃ h : X.IsAdmissible ∧ X.HasFiniteLength, (∃ ψ, X.HasInfinitesimalCharacter ψ) ∧ S ⟨X, h⟩) →
  Submodule.span ℤ ((grothendieckGroup.ofObject R) '' {X | S X}) = ⊤ ∧
  ∀ X : FiniteLengthHarishChandraModule.{u,v,max v w} R, X.val.IsIrreducible →
    ∃ (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) (n : ℕ) (a : Fin n → ℤ)
      (Y : Fin n → FiniteLengthHarishChandraModule.{u,v,max v w} R),
      X.val.HasInfinitesimalCharacter ξ ∧
      (∀ j, S (Y j) ∧ (Y j).val.HasInfinitesimalCharacter ξ) ∧
      grothendieckGroup.ofObject R X = ∑ j, a j • grothendieckGroup.ofObject R (Y j)

end Langlands.RealReductive
