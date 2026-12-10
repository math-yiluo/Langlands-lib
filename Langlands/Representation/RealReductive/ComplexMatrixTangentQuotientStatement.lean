import Langlands.Representation.Archimedean.RelativeCohomologyTangent
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.Pair
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

/-- The complexified tangent quotient for `GL_n(ℂ) / U(n)` is the matrix
representation of `U(n)` by conjugation. The compact Cartan involution
acts on the quotient by negation. -/
def ComplexMatrixTangentQuotientStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    (∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a) →
    ∀ (eL : R.complexLieAlgebra ≃ₗ[ℂ] ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ),
    (∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ())) →
    ∃ e : (R.complexLieAlgebra ⧸ R.kAlgebra.toSubmodule) ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      (∀ X : R.lieAlgebra, e (R.kAlgebra.toSubmodule.mkQ ((1 : ℂ) ⊗ₜ[ℝ] X)) =
        (X : MatrixAlgebra n) () + ((X : MatrixAlgebra n) ()).conjTranspose) ∧
      (∀ (k : R.maximalCompact) x, e (R.harishChandraPair.tangentAction k x) =
        matrixOf (k : ComplexGroup n) * e x * matrixOf (k : ComplexGroup n)⁻¹) ∧
      (∀ x, e (R.kAlgebra.toSubmodule.mkQ (R.lieCartan.baseChange ℂ x)) =
        -e (R.kAlgebra.toSubmodule.mkQ x))

end Langlands.RealReductive
