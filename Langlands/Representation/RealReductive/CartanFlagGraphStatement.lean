import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Langlands.Representation.RealReductive.AdjointEndNormed
import Langlands.LinearAlgebra.WeightedBasisFiltration

open Module Langlands.RealReductive.AdjointEnd Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Polynomial equations for the flag incidence relation and their tangent constraints. -/
def CartanFlagGraphStatement (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]
    (ι : Type*) [Fintype ι] : Prop :=
  let E := Module.End ℂ L
  ∀ (b : Basis ι ℂ L) (w : ι → ℝ) (k : E),
    ∃ (m : ℕ) (p : E × E × E → Fin m → ℝ), HasPolynomialCoordinates p ∧
      (∀ a N T : E, (∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) →
        (∀ z ∈ LieAlgebra.center ℂ L, N z = z) →
        (∀ i, N (b i) - b i ∈ Fgt b (-w) ((-w) i)) → IsUpper b w T →
        k * N * T = a * (k * N) → p (a, N, T) = 0) ∧
      ∀ a N T C D U : E, fderiv ℝ p (a, N, T) (C, D, U) = 0 →
        (∀ x y, D ⁅x, y⁆ = ⁅D x, N y⁆ + ⁅N x, D y⁆) ∧
        (∀ z ∈ LieAlgebra.center ℂ L, D z = 0) ∧
        (∀ i, D (b i) ∈ Fgt b (-w) ((-w) i)) ∧ IsUpper b w U ∧
        k * D * T + k * N * U = C * (k * N) + a * (k * D)

end Langlands.RealReductive
