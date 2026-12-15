import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.AdjointEndNormed
import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
import Mathlib.Analysis.Calculus.FDeriv.Basic

open Langlands.LinearLieGroup Module Langlands.RealReductive.AdjointEnd
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Polynomial equations on the graph of the complex adjoint matrix whose
linearizations force both variations to arise from one Lie algebra element. -/
def AdjointPolynomialGraphStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  letI := moduleNormedRing A
  letI := moduleNormedAlgebra A
  let L := R.complexLieAlgebra
  let E := Module.End ℂ L
  ∃ (m n : ℕ) (p : A × E → (Fin m → ℝ) × (Fin n → ℝ)), HasPolynomialCoordinates p ∧
    ∀ g : G, let x := (R.toUnits g).val
             let a := (R.complexAdjointUnits g).val
             p (x, a) = 0 ∧ ∀ v, fderiv ℝ p (x, a) v = 0 →
               ∃ X : R.lieAlgebra, v.1 = x * (X : A) ∧
                 v.2 = a * LieAlgebra.ad ℂ L ((1 : ℂ) ⊗ₜ[ℝ] X)

end Langlands.RealReductive
