import Langlands.Global.Factors.CuspidalPairFunctionalEquationReduction
import Langlands.Global.Factors.CuspidalPairPartialGammaReduction
import Langlands.Global.Factors.CuspidalPairPartialGammaEquationProof
import Langlands.Global.Factors.CuspidalSatakeBoundReduction
import Langlands.Automorphic.IrreducibleCentralCharacterProof

/-! # The completed Rankin–Selberg functional equation of cuspidal pairs

A proof of `Langlands.Global.CuspidalPairCompletedEquationStatement` (Cogdell 2004, proof of
Theorem 4.1, printed pp.219–220; Getz–Hahn 2024, Theorem 11.7.1): the reduction
`cuspidalPairCompletedEquation_of_satakeBound_of_partialGamma` applied to the Satake bound
`cuspidalSatakeBoundReduction Automorphic.OperatorRealization.irreducibleCentralCharacter` and to
the partial equation with integral gamma factors `cuspidalPairPartialGammaEquation`. See the
paired Markdown.
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **Cogdell 2004, Theorem 4.1; Getz–Hahn 2024, Theorem 11.7.1**: for every admissible
exceptional set `S`, every finite factor choice unramified outside `S` and all archimedean
data, the completed Rankin–Selberg L-function of a pair of cuspidal realizations is an
absolutely convergent Euler product on a right half-plane, continues meromorphically to `ℂ`
and satisfies the functional equation at `1 - s` with the contragredient pair. -/
theorem cuspidalPairCompletedEquation : CuspidalPairCompletedEquationStatement.{u, uQ} :=
  cuspidalPairCompletedEquation_of_satakeBound_of_partialGamma
    (cuspidalSatakeBoundReduction Automorphic.OperatorRealization.irreducibleCentralCharacter)
    cuspidalPairPartialGammaEquation

end Langlands.Global
