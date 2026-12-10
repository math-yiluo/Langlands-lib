import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement
import Langlands.Representation.RealReductive.JacquetModule

/-! # Finite length of the contravariant Jacquet module -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- In inner type, for a minimal parabolic pair `P` and a finitely generated admissible
`(𝔤_ℂ, K)`-module `X`, the Jacquet module `X^*[𝔫]` is stable under the transposed action of
`𝔤_ℂ`, and the lattice of its `𝔤_ℂ`-stable subspaces satisfies the descending and the
ascending chain conditions. -/
def JacquetModuleFiniteLengthStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ X : GKModule.{u, v, w} R, X.IsAdmissible → X.IsFinitelyGenerated →
      X.IsLieStableDual (X.jacquetModule P) ∧
        WellFoundedLT (X.JacquetSubmodules P) ∧ WellFoundedGT (X.JacquetSubmodules P)

end Langlands.RealReductive
