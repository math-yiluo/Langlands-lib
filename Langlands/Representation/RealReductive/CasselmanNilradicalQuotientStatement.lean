import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.ComplexNilradical
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement

/-! # The nilradical quotient of a finitely generated admissible module -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- In inner type, for the nilradical `𝔫` of a minimal parabolic pair and a nonzero finitely
generated admissible `(𝔤_ℂ, K)`-module `X`, the quotient `X ⧸ 𝔫_ℂ X` is finite-dimensional and
nonzero. -/
def CasselmanNilradicalQuotientStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ X : GKModule.{u, v, w} R, X.IsAdmissible → X.IsFinitelyGenerated →
      Nontrivial X.Space →
      FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1) ∧ X.nilradicalPower P 1 ≠ ⊤

end Langlands.RealReductive
