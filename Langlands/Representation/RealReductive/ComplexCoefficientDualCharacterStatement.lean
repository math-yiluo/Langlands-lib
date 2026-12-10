import Langlands.Representation.Archimedean.LinearActionAndDual
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

/-- In the complex matrix realization the contragredient has the infinitesimal
character of the componentwise negative reversed highest weight. -/
def ComplexCoefficientDualCharacterStatement : Prop :=
  ∀ (n : ℕ) (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W) (wt : Bool → Fin n → ℤ),
    IsIrreducibleLieRepresentation ξ → IsHarrisUnitaryHighestWeight ξ wt →
    HasInfinitesimalCharacterOfWeight (contragredientLie ξ) (fun b i => -wt b i.rev)

end Langlands.RealReductive
