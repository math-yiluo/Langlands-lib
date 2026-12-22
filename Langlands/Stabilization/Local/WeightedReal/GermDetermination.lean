import Langlands.Stabilization.Local.WeightedReal.GermEvaluation

/-! # Determining logarithmic germ tensors from compact tests -/

noncomputable section

open Langlands.GMFamily
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

/-- MW V.6.2, p. 566. Scalar weak classes on all tests determine the tensor
with distribution coefficients. In the case of zero root restrictions the
identification with the coefficient space evaluates any lift at any point. -/
def GermDeterminationStatement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : Prop :=
  (∀ (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
      (F : Type*) [AddCommGroup F] [Module ℂ F] (π : F →ₗ[ℂ] X),
      Function.Surjective π → ∀ (D : Submodule ℂ (X →L[ℂ] ℂ))
        (z z' : logFunctions R a ⊗[ℂ] D),
      toTensorGerm R a D z = toTensorGerm R a D z' ↔
        ∀ f : F, WeaklyEquivalent R a
          (fun H => (evalLift R a D H z).val (π f))
          (fun H => (evalLift R a D H z').val (π f))) ∧
  ((∀ α ∈ R, restrictedRoot a α = 0) →
    projectedForms R a = ∅ ∧
    ∀ (D : Type*) [AddCommGroup D] [Module ℂ D],
      ∃ e : GermSpace R a ⊗[ℂ] D ≃ₗ[ℂ] D,
        (∀ (z : logFunctions R a ⊗[ℂ] D) (H : regular R a),
          e (toTensorGerm R a D z) = evalLift R a D H z) ∧
        ∀ d : D, e.symm d = toTensorGerm R a D (1 ⊗ₜ[ℂ] d))

end Langlands.Stabilization.Local.WeightedReal.LogGerms
