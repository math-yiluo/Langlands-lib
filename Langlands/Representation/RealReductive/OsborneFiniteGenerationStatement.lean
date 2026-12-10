import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.ComplexNilradical
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement

/-! # Osborne's finite generation over the nilradical of a minimal parabolic -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- In inner type, a finitely generated admissible `(𝔤_ℂ, K)`-module is finitely generated over
the enveloping algebra `U(𝔫_ℂ)` of the nilradical of a minimal parabolic pair. -/
def OsborneFiniteGenerationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ X : GKModule.{u, v, w} R, X.IsAdmissible → X.IsFinitelyGenerated →
      X.IsNilradicalFinitelyGenerated P

end Langlands.RealReductive
