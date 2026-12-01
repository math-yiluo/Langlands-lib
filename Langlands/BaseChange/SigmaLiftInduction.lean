import Langlands.BaseChange.SigmaLiftCharacterIdentity.Proof
import Langlands.BaseChange.SigmaLiftInductionFromTwistedFormula
import Langlands.BaseChange.TwistedInducedCharacterFormula

/-! # Sigma-lifts and irreducible normalized parabolic induction -/

namespace Langlands.BaseChange

/-- Sigma-lifts commute with normalized parabolic induction when both products are
irreducible, with lift constant the product of the inducing constants. -/
theorem sigmaLiftInduction.{u, v, uV, uW} :
    SigmaLiftInductionStatement.{u, v, uV, uW} :=
  sigmaLiftInduction_of_twistedFormula
    sigmaLiftCharacterIdentity.{u, v, uV, uW}
    sigmaLiftCharacterIdentity.{u, v, max u uV, max v uW}
    twistedInducedCharacterFormula.{u, u, uV}
    twistedInducedCharacterFormula.{u, v, uW}

end Langlands.BaseChange
