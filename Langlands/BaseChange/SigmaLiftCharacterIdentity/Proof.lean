import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.ConcordantIntegralComparison
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.TwistedWeylHaarLocalPushforwards
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-! # The σ-lift character identity -/

namespace Langlands.BaseChange

/-- The σ-lift condition on concordant test functions is equivalent to the Shintani
identity at associated regular points, with the same constant. -/
theorem sigmaLiftCharacterIdentity.{u, v, uV, uW} :
    SigmaLiftCharacterIdentityStatement.{u, v, uV, uW} :=
  sigmaLiftCharacterIdentityReduction
    (concordantIntegralComparisonReduction ordinaryWeylHaarLocalPushforwards
      twistedWeylHaarLocalPushforwards regularSemisimpleOpenConull sigmaRegularOpenConull)
    twistedCharacterLocalIntegrability.{u, u, uV}
    twistedCharacterLocalIntegrability.{u, v, uW}

end Langlands.BaseChange
