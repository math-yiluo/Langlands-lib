import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement

/-! # Finite generation of minimal principal series -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- In inner type, the Harish-Chandra module of a principal series for a minimal
parabolic is finitely generated over the complex enveloping algebra. -/
def MinimalPrincipalSeriesFiniteGenerationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ (d : MinimalPrincipalSeriesData.{u, v, w} P) (Y : d.HarishChandraModule),
      Y.toGKModule.IsFinitelyGenerated

end Langlands.RealReductive
