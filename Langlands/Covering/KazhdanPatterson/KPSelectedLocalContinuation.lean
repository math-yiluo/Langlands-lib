import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # A normalized continuation of a selected local integral -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory

/-- A selected local value is holomorphic on the shifted half-space and satisfies the
cleared Euler-denominator identity with the ordinary integral in the right half-space. -/
def IsKPSelectedLocalContinuation {V E X F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [MeasurableSpace F] (μ : Measure F) (z : V → ℂ) (β : ℝ) (Q : ℂ → ℂ)
    (value : V → E → ℂ) (point : X → E) (kernel : V → X → F → ℂ) : Prop :=
  (∀ y, DifferentiableOn ℂ (fun ν => value ν y) {ν | -1 < β + (z ν).re}) ∧
    ∀ ν, 0 < β + (z ν).re → ∀ x,
      Measurable (kernel ν x) ∧ Integrable (kernel ν x) μ ∧
        Q (z ν + 1) * value ν (point x) = Q (z ν) * ∫ t, kernel ν x t ∂μ

end Langlands.KazhdanPatterson
