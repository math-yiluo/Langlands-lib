import Langlands.Representation.Archimedean.CircleWeightDifferential
import Langlands.Representation.Archimedean.Kostant.ProductGradingHighestWeight
import Langlands.Representation.Archimedean.LinearActionAndDual
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.Kostant Langlands.Shimura
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe w

/-- The circle in the diagonal phase torus with coordinate powers `a`. -/
def compactDiagonalCircle {n : ℕ} (a : Fin n → ℤ) : Circle →* (Fin n → Circle) :=
  MonoidHom.pi fun i => zpowGroupHom (a i)

/-- The compact diagonal generator in the two complex matrix factors. -/
def compactDiagonalGrading {n : ℕ} (a : Fin n → ℤ) : HarrisUnitaryLieAlgebra n Bool :=
  productDiagonalGrading (fun b i => if b then -(a i : ℝ) else (a i : ℝ))

/-- The dual highest weight for opposite Borels is the top circle weight and
its line carries the corresponding full diagonal torus character. -/
def ComplexCoefficientDualTopWeightStatement : Prop :=
  ∀ (n : ℕ) (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W)
    (wt : Bool → Fin n → ℤ),
    IsIrreducibleLieRepresentation ξ → IsHarrisUnitaryHighestWeight ξ wt →
    ∀ (ρ : Representation ℂ (Fin n → Circle) (Module.Dual ℂ W)),
    (∀ a, HasCircleDifferential (ρ.comp (compactDiagonalCircle a))
      (contragredientLie ξ (compactDiagonalGrading a))) →
    ∀ (c : Fin n → ℤ), StrictAnti c →
    let ν (i : Fin n) := -wt false i.rev + wt true i
    let m := ∑ i, ν i * c i
    ∃ f : Module.Dual ℂ W, f ≠ 0 ∧
      circleWeightSpace (fun z => ρ (compactDiagonalCircle c z)) m = Submodule.span ℂ {f} ∧
      (∀ k : ℤ, m < k → circleWeightSpace (fun z => ρ (compactDiagonalCircle c z)) k = ⊥) ∧
      ∀ z : Fin n → Circle, ρ z f = (∏ i, (z i : ℂ) ^ ν i) • f

end Langlands.RealReductive
