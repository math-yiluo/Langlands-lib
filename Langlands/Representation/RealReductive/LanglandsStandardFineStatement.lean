import Langlands.Representation.RealReductive.CharacterGenerationStatement
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.LanglandsClassification.Data

/-! # Fine realization of a Langlands standard module -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A Langlands standard module is admissible of finite length, has a single
infinitesimal character and admits a realization by fine basic induction. -/
def LanglandsStandardFineStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    let X := hilbertGKModule R (P.normalizedInduction σ ν)
    X.IsAdmissible ∧ X.HasFiniteLength ∧ (∃ ξ, X.HasInfinitesimalCharacter ξ) ∧
      ∃ (Q : ParabolicPair R) (δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual),
        Q.IsFineBasicData δ η ∧ X.IsOfHilbertRepresentation (Q.normalizedInduction δ η)

end Langlands.RealReductive
