import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight
import Langlands.Representation.Archimedean.LinearActionAndDual
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

/-- In the dual coefficient module, the upper Borel in the first factor and the
lower Borel in the second have highest weight `(-w₀ wt₁, -wt₂)`. -/
def ComplexCoefficientDualCompactWeightStatement : Prop :=
  ∀ (n : ℕ) (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W)
    (wt : Bool → Fin n → ℤ),
    IsIrreducibleLieRepresentation ξ → IsHarrisUnitaryHighestWeight ξ wt →
    ∀ (c : Fin n → ℝ), StrictAnti c →
    ∃ f : Module.Dual ℂ W,
      IsProductHighestWeightVectorFor (contragredientLie ξ)
        (fun b i => if b then -c i else c i)
        (fun b i => if b then -(wt true i : ℂ) else -(wt false i.rev : ℂ)) f

end Langlands.RealReductive
