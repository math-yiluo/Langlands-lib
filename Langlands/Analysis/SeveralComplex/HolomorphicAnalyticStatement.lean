import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Holomorphic functions of several complex variables are analytic -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex

/-- A function on an open subset `U` of `ℂ^d` that is complex differentiable at every point of
`U` is analytic at every point of `U`: near each point it is the sum of a convergent power
series. -/
def HolomorphicAnalyticStatement : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ),
    IsOpen U → DifferentiableOn ℂ f U → AnalyticOnNhd ℂ f U

end Langlands.Analysis.SeveralComplex
