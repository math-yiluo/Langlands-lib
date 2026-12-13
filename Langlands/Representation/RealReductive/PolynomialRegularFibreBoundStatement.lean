import Langlands.Representation.RealReductive.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The number of points of a fibre with injective derivative is uniformly
bounded, even after varying the linear projection of a fixed polynomial map. -/
def PolynomialRegularFibreBoundStatement
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] : Prop :=
  ∀ f : E → F, (∀ l : Module.Dual ℝ F, (fun x => l (f x)) ∈ polynomialFunctions E) →
    ∃ N : ℕ, ∀ (L : F →ₗ[ℝ] F) (z : F),
      Set.Finite {x | L (f x) = z ∧ Function.Injective (L ∘ fderiv ℝ f x)} ∧
      Set.ncard {x | L (f x) = z ∧ Function.Injective (L ∘ fderiv ℝ f x)} ≤ N

end Langlands.RealReductive
