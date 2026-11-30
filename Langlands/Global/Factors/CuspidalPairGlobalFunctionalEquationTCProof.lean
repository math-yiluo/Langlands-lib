import Langlands.Global.Factors.CuspidalArchimedeanParameterExistenceTCProof
import Langlands.Global.Factors.CuspidalPairCompletedEquationTCProof
import Langlands.Global.Factors.CuspidalPairFunctionalEquationReductionTCProof
import Langlands.Global.Factors.CuspidalPairLocalDataProof

/-! # The completed global pair equation over totally complex fields

`cuspidalPairGlobalFunctionalEquationTC` proves `CuspidalPairGlobalFunctionalEquationTCStatement`
by applying the reduction `cuspidalPairFunctionalEquationReductionTC` to its three inputs: the
local data of cuspidal pairs (`cuspidalPairLocalData`), the complex-place parameters of cuspidal
realizations (`cuspidalArchimedeanParameterExistenceTC`) and the completed equation at every
admissible finite exceptional set (`cuspidalPairCompletedEquationTC`). See the paired Markdown.
-/

universe u uQ

namespace Langlands.Global

/-- **The completed global Rankin–Selberg equation over totally complex fields.** The actual
finite factor data, the archimedean components and parameters, and one common finite exceptional
set exist, and every finite factor choice satisfies the completed equation at that set for the
pair and its contragredient. -/
theorem cuspidalPairGlobalFunctionalEquationTC :
    CuspidalPairGlobalFunctionalEquationTCStatement.{u, uQ} :=
  cuspidalPairFunctionalEquationReductionTC cuspidalPairLocalData
    cuspidalArchimedeanParameterExistenceTC cuspidalPairCompletedEquationTC

end Langlands.Global
