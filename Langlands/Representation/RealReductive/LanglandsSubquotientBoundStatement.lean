import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.LanglandsClassification.Data
import Langlands.Representation.RealReductive.LanglandsClassification.InducedClosedChamberGrowthStatement
import Langlands.Representation.RealReductive.InnerType

/-! # Strict decrease of the real parameter for proper submodules -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Suppose a Langlands quotient also occurs as a quotient of a proper submodule
of a standard module. In common standard position its real parameter has strictly
smaller squared trace norm than that of the standard module. -/
def LanglandsSubquotientBoundStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y : GKModule.{u, v, max v w} R),
    P.IsStandardIn P₀ → P'.IsStandardIn P₀ →
    IsLanglandsData P σ ν → IsLanglandsData P' σ' ν' → IsLanglandsQuotient P σ ν Y →
    let X := hilbertGKModule R (P'.normalizedInduction σ' ν')
    ∀ U : X.StableLattice, U < ⊤ →
    ∀ q : (X.ofStable U).Space →ₗ[ℂ] Y.Space,
    (X.ofStable U).IsIntertwiner Y q → Function.Surjective q →
    ∀ (a : P.splitPart) (a' : P'.splitPart),
      (∀ H : P.splitPart, traceForm (a : 𝔸) (H : 𝔸) = (ν H).re) →
      (∀ H : P'.splitPart, traceForm (a' : 𝔸) (H : 𝔸) = (ν' H).re) →
      traceForm (a : 𝔸) (a : 𝔸) < traceForm (a' : 𝔸) (a' : 𝔸)

end Langlands.RealReductive
