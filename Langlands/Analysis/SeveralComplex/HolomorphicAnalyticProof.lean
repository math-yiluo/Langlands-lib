import Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-! # Holomorphic functions of several complex variables are analytic: proof

The theorem `Langlands.Analysis.SeveralComplex.holomorphicAnalytic` proves
`HolomorphicAnalyticStatement`. It is the case `E = Fin d → ℂ`, `F = ℂ` of the Library theorem
`Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn`.
-/

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex

/-- **Holomorphic functions of several complex variables are analytic.** A function on an open
subset of `ℂ^d` that is complex differentiable there is analytic at every point of it. -/
theorem holomorphicAnalytic : HolomorphicAnalyticStatement :=
  fun _ _ _ hU hf => analyticOnNhd_of_differentiableOn hU hf

end Langlands.Analysis.SeveralComplex
