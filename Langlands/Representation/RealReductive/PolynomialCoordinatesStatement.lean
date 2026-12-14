import Langlands.Representation.RealReductive.Basic

set_option autoImplicit false

namespace Langlands.RealReductive

/-- Polynomiality tested by arbitrary real linear functionals on the target. -/
def HasPolynomialCoordinates {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (p : E → F) : Prop :=
  ∀ l : Module.Dual ℝ F, (fun x => l (p x)) ∈ polynomialFunctions E

/-- Bilinear combinations of polynomial maps are polynomial when the first
factor takes values in a finite-dimensional real vector space. -/
def PolynomialCoordinatesStatement (E F G H : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] [AddCommGroup G] [Module ℝ G]
    [AddCommGroup H] [Module ℝ H] : Prop :=
  ∀ (B : F →ₗ[ℝ] G →ₗ[ℝ] H) (p : E → F) (q : E → G), HasPolynomialCoordinates p →
    HasPolynomialCoordinates q → HasPolynomialCoordinates (fun x => B (p x) (q x))

end Langlands.RealReductive
