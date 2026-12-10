import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.Pair
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Compact and Lie algebra coordinates for a matrix realization of `GL_n(ℂ)`. -/
def ComplexGeneralLinearCoordinatesStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
    ∃ (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
      (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (eP : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool),
      (∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n)) ∧
      (∀ (z : ℂ) (X : R.lieAlgebra),
        eL (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ())) ∧
      (∀ (z : ℂ) (X : R.lieAlgebra),
        eP (z ⊗ₜ[ℝ] X) = z • complexification (X : MatrixAlgebra n)) ∧
      (∀ X : R.lieAlgebra, IsComplexTangent (fun t => R.exp (t • X)) (X : MatrixAlgebra n)) ∧
      (∀ (k : R.maximalCompact) x,
        eP (R.pairAdjoint k x) =
          complexification ((k : ComplexGroup n) : MatrixAlgebra n) * eP x *
            complexification (((k : ComplexGroup n)⁻¹ : ComplexGroup n) : MatrixAlgebra n))

end Langlands.RealReductive
