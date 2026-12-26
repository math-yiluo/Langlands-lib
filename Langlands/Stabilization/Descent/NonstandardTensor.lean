import Langlands.Endoscopy.SimultaneousTransfer
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-! # Testing nonstandard transport on products of local tests -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.SimultaneousTransfer Module
open scoped TensorProduct

variable {V : Type} [Fintype V]

/-- The product pairing on tensors of distributions on the test quotients. -/
def productEvaluation (A : V → Tests.{0,0}) (M : ∀ v, Submodule ℂ (Dual ℂ (A v).Q))
    (f : ∀ v, (A v).Test) : (⨂[ℂ] v, ↥(M v)) →ₗ[ℂ] ℂ :=
  (PiTensorProduct.dualDistrib.comp (PiTensorProduct.map fun v => (M v).subtype)).flip
    (PiTensorProduct.tprod ℂ fun v => (A v).classOf (f v))

/-- Equality of finite distribution tensors and the matching test criterion
for the product of the local transports in MW VI.5.6. -/
def NonstandardTensorStatement : Prop :=
  ∀ {V : Type} [Fintype V] (A : V → Tests.{0,0}) (M : ∀ v, Submodule ℂ (Dual ℂ (A v).Q)),
    (∀ x y : ⨂[ℂ] v, ↥(M v), (∀ f, productEvaluation A M f x = productEvaluation A M f y) →
      x = y) ∧
    ∀ (B : V → Tests.{0,0}) (N : ∀ v, Submodule ℂ (Dual ℂ (B v).Q))
      (j : ∀ v, M v →ₗ[ℂ] N v) (m : ∀ v, (A v).Test → (B v).Test → Prop),
      (∀ v g, ∃ f, m v f g) →
      (∀ v (d : M v) f g, m v f g →
        d.val ((A v).classOf f) = (j v d).val ((B v).classOf g)) →
      ∀ (x : ⨂[ℂ] v, ↥(M v)) (y : ⨂[ℂ] v, ↥(N v)),
        PiTensorProduct.map j x = y ↔
        ∀ (f : ∀ v, (A v).Test) (g : ∀ v, (B v).Test), (∀ v, m v (f v) (g v)) →
          productEvaluation A M f x = productEvaluation B N g y

end Langlands.Stabilization.Descent.Nonstandard
