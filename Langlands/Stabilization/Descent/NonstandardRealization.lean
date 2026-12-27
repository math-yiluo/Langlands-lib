import Langlands.Stabilization.Descent.NonstandardTensor

/-! # Realizing a multilinear functional by a distribution tensor -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.SimultaneousTransfer Module
open scoped TensorProduct

/-- A functional on families of tests depends only on the evaluations
by finite-dimensional subspaces of the specified distribution spaces. -/
def FiniteEvaluations {V : Type} (A : V → Tests.{0,0})
    (M : ∀ v, Submodule ℂ (Dual ℂ (A v).Q)) (H : (∀ v, (A v).Test) → ℂ) : Prop :=
  ∃ W : ∀ v, Submodule ℂ ↥(M v), (∀ v, FiniteDimensional ℂ (W v)) ∧
    ∀ f g, (∀ v (d : W v), d.val.val ((A v).classOf (f v)) =
      d.val.val ((A v).classOf (g v))) → H f = H g

/-- Criterion for the algebraic tensor interpretation in MW VI.5.6. -/
def NonstandardRealizationStatement : Prop :=
  ∀ {V : Type} [Fintype V] (A : V → Tests.{0,0}) (M : ∀ v, Submodule ℂ (Dual ℂ (A v).Q))
    (H : MultilinearMap ℂ (fun v => (A v).Test) ℂ),
    FiniteEvaluations A M H ↔
      ∃! x : ⨂[ℂ] v, ↥(M v), ∀ f, productEvaluation A M f x = H f

end Langlands.Stabilization.Descent.Nonstandard
