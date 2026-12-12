import Langlands.Representation.RealReductive.TwistedEulerPoincareValueStatement

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false

def ClozelComplexCoefficientStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, ∀ σ : AlgebraInvolution ℝ (MatrixAlgebra n),
    (∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p) →
  ∀ κ : Fin n → ℤ, Antitone κ →
  ∃ F : HilbertRepresentation.{0,0} (ComplexGroup n), FiniteDimensional ℂ F.Space ∧
  ∃ ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ F.Space,
    IsIrreducibleLieRepresentation ξ ∧
    IsHarrisUnitaryHighestWeight ξ (fun b => baseChangeWeight κ (!b)) ∧
    (∀ (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n), IsComplexTangent c X →
      ∀ x : F.Space, HasDerivAt (fun t => F.action (c t) x) (ξ (complexification X) x) 0) ∧
  ∃ θF : F.Space →L[ℂ] F.Space,
    (∀ g, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF) ∧
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space

end Langlands.RealReductive.Bridge
