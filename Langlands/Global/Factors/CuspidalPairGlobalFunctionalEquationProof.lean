import Langlands.Global.Factors.CuspidalPairFunctionalEquationReduction
import Langlands.Global.Factors.CuspidalPairLocalDataProof
import Langlands.Global.Factors.CuspidalArchimedeanParameterExistenceProof
import Langlands.Global.Factors.CuspidalPairCompletedEquationProof

/-! # The completed global Rankin–Selberg functional equation of cuspidal pairs

`cuspidalPairGlobalFunctionalEquation` proves `CuspidalPairGlobalFunctionalEquationStatement`
(Cogdell 2004, Theorem 4.1; Getz–Hahn 2024, Theorem 11.7.1) by applying the reduction
`cuspidalPairFunctionalEquationReduction` to its three inputs: the local data of cuspidal pairs
(`cuspidalPairLocalData`), the archimedean standard-module parameters of cuspidal realizations
(`cuspidalArchimedeanParameterExistence`) and the completed equation at every admissible finite
exceptional set (`cuspidalPairCompletedEquation`). See the paired Markdown.
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

/-- **The completed global Rankin–Selberg functional equation of cuspidal pairs**
(Cogdell 2004, Theorem 4.1; Getz–Hahn 2024, Theorem 11.7.1). For actual cuspidal pairs over a
number field, the finite factor data, the archimedean components of `ψ` and the archimedean
parameters of the four realizations exist, and one finite set `S` of finite places contains
the four exceptional sets and supports `ψ`, such that every finite factor choice is
unramified outside `S` and satisfies the completed equation
`Λ(s) = (∏_(v ∈ S) ε_v(s)) ε_∞(s) Λ∨(1 - s)` with the contragredient pair. -/
theorem cuspidalPairGlobalFunctionalEquation :
    CuspidalPairGlobalFunctionalEquationStatement.{u, uQ} :=
  cuspidalPairFunctionalEquationReduction cuspidalPairLocalData
    cuspidalArchimedeanParameterExistence cuspidalPairCompletedEquation

end Langlands.Global
