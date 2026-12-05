import Langlands.Global.Factors.CuspidalPairPartialGammaReduction
import Langlands.Global.Factors.CuspidalPairPartialGammaEquationProof

/-! # Continuation and functional equation of cuspidal pairs

A proof of `Langlands.Global.CuspidalPairContinuationStatement` (Cogdell 2004, proof of
Theorem 4.1, printed pp.219–220; Getz–Hahn 2024, Theorem 11.7.1, in the completed form without
the absolute convergence of the Euler products): the reduction
`cuspidalPairPartialGammaReduction` applied to the partial equation with integral gamma factors
`cuspidalPairPartialGammaEquation`. See the paired Markdown.
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **Cogdell 2004, Theorem 4.1; Getz–Hahn 2024, Theorem 11.7.1** (without absolute
convergence): for every admissible exceptional set `S`, every finite factor choice unramified
outside `S` and all archimedean data, the completed Rankin–Selberg L-functions of a pair of
cuspidal realizations and of the contragredient pair continue meromorphically to `ℂ`, agree
with the archimedean factors times the finite Euler products on a right half-plane wherever
these products converge, and satisfy the functional equation at `1 - s`. -/
theorem cuspidalPairContinuation : CuspidalPairContinuationStatement.{u, uQ} :=
  cuspidalPairPartialGammaReduction cuspidalPairPartialGammaEquation

end Langlands.Global
