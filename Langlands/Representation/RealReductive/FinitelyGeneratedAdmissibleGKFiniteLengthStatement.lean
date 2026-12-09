import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Finite length of finitely generated admissible modules -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Finite generation over `U(𝔤_ℂ)` for the action extending the Lie algebra action. -/
def GKModule.IsFinitelyGenerated (X : GKModule.{u, v, w} R) : Prop :=
  letI : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space :=
    Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
  Module.Finite (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space

/-- In inner type, an admissible `(𝔤_ℂ, K)`-module finitely generated over `U(𝔤_ℂ)`
satisfies both chain conditions on stable subspaces. -/
def FinitelyGeneratedAdmissibleGKFiniteLengthStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ X : GKModule.{u, v, w} R, X.IsAdmissible → X.IsFinitelyGenerated → X.HasFiniteLength

end Langlands.RealReductive
