import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # The matrix determinant in the Lefschetz density -/

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

local notation "𝔭[" n "]" => LinearMap.ker
  (LinearMap.id - AlgebraInvolution.linear (compactInvolution n))

/-- In the matrix realization of `GL_n(ℂ)`, the determinant in the Lefschetz density at `k`
is the complexification of the real self-adjoint block determinant at `k⁻¹`. -/
def ComplexLefschetzDensityDeterminantStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
    ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
      (∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
        dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
      ∀ (D : (compactInvolution n).unitary → 𝔭[n] →ₗ[ℝ] 𝔭[n]),
        (∀ k X, (D k X : MatrixAlgebra n) = (X : MatrixAlgebra n) + σ.twistLinear k.val X) →
        ∀ k : (compactInvolution n).unitary,
          (1 - R.complexPProjection ∘ₗ
            (R.complexAdjoint (k.val⁻¹)).toLinearEquiv.toLinearMap ∘ₗ
            dθ ∘ₗ R.complexPInclusion).det = Complex.ofReal (D k⁻¹).det

end Langlands.RealReductive
