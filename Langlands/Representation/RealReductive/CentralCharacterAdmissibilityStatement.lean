import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthStatement
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

/-! # Admissibility of finitely generated modules with an infinitesimal character -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- A `(𝔤_ℂ, K)`-module that is finitely generated over `U(𝔤_ℂ)` and on which the centre
`Z(𝔤_ℂ)` acts through a character is admissible. -/
def CentralCharacterAdmissibilityStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (X : GKModule.{u, v, w} R), X.IsFinitelyGenerated →
    ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      HasSpecifiedInfinitesimalCharacter R X.lieAction χ → X.IsAdmissible

end Langlands.RealReductive
