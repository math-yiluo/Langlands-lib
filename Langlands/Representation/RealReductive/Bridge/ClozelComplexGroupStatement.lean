import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionStatement

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

def ClozelComplexGroupStatement : Prop :=
  ∀ n p : ℕ, ∀ σ : AlgebraInvolution ℝ (MatrixAlgebra n),
    (∀ X : MatrixAlgebra n, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p) →
  ∃ R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n),
    (∀ g, R.toUnits g = g) ∧ (∀ X, R.dagger X = compactInvolution n X) ∧
    R.maximalCompact = (compactInvolution n).unitary ∧
    (∀ k ∈ R.maximalCompact, σ.inverseUnits k ∈ R.maximalCompact) ∧
    ∃ dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra,
      ∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -σ (X : MatrixAlgebra n) →
        dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y

end Langlands.RealReductive.Bridge
