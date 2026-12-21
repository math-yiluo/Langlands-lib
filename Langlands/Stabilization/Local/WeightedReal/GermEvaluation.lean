import Langlands.Stabilization.Local.WeightedReal.LogGerms
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Evaluation of vector-valued logarithmic germs through lifts -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E) (D : Type*) [AddCommGroup D] [Module ℂ D]

/-- Pass from a logarithmic representative with coefficients in `D` to its germ. -/
def toTensorGerm : logFunctions R a ⊗[ℂ] D →ₗ[ℂ] GermSpace R a ⊗[ℂ] D :=
  (weakKernel R a).mkQ.rTensor D

/-- Evaluate a lift at a regular point, linearly in the tensor. -/
def evalLift (H : regular R a) : logFunctions R a ⊗[ℂ] D →ₗ[ℂ] D :=
  let ev : logFunctions R a →ₗ[ℂ] ℂ :=
    (LinearMap.proj H).comp (logFunctions R a).toSubmodule.subtype
  (TensorProduct.lid ℂ D).toLinearMap.comp (ev.rTensor D)

/-- Vector-valued errors that are finite sums of weakly vanishing logarithmic
functions times fixed vectors. -/
def weakVectorErrors : Submodule ℂ (regular R a → D) :=
  Submodule.span ℂ {f | ∃ (w : weakKernel R a) (d : D), f = fun H => w.val.val H • d}

/-- MW V.6.2, p. 565. Lifts exist, and their evaluations agree up to weak
errors. This persists under linear tests with logarithmic coefficients. -/
def GermEvaluationStatement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
    (D : Type*) [AddCommGroup D] [Module ℂ D] : Prop :=
  Function.Surjective (toTensorGerm R a D) ∧
  ∀ z z' : logFunctions R a ⊗[ℂ] D, toTensorGerm R a D z = toTensorGerm R a D z' →
    (fun H => evalLift R a D H z - evalLift R a D H z') ∈ weakVectorErrors R a D ∧
    ∀ L : D →ₗ[ℂ] logFunctions R a,
      WeaklyEquivalent R a (fun H => (L (evalLift R a D H z)).val H)
        (fun H => (L (evalLift R a D H z')).val H)

end Langlands.Stabilization.Local.WeightedReal.LogGerms
