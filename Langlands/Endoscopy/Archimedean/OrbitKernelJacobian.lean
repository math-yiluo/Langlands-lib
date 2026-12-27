import Langlands.Endoscopy.Archimedean.PaleyWienerDecomposition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A polynomial orbit kernel from a Jacobian -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.PW

universe u

/-- Invariant polynomials with prescribed Jacobian give a kernel separating
the identity term in polynomial orbit sums. -/
def OrbitKernelJacobianStatement : Prop :=
  ∀ (n : ℕ) (W : Type u) [Group W] (A : ReflectionAction n W),
    Function.Injective A.act →
    ∀ P : Fin n → Parameter n → ℂ, (∀ i, P i ∈ polynomialFns n) →
      (∀ i, A.Invariant (P i)) →
      ∀ c : ℂ, c ≠ 0 →
        (∀ z, (Matrix.of fun i j => fderiv ℂ (P i) z (EuclideanSpace.single j 1)).det =
          c * ∏ L ∈ A.forms, L z) →
        ∃ m, Nonempty (A.OrbitKernel m)

end Langlands.Endoscopy.Archimedean.PW
