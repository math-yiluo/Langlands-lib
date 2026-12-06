import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.BaseChange.SigmaLiftFibreReduction

/-! # Fibres of σ-lifting for essentially square-integrable representations -/

namespace Langlands.BaseChange

/-- Two irreducible admissible essentially square-integrable representations with a common
σ-lift differ by a determinant character trivial on norms. -/
theorem sigmaLiftFibre.{u, v, uV, uV', uW} :
    SigmaLiftFibreStatement.{u, v, uV, uV', uW} :=
  sigmaLiftFibre_of_ellipticTraceSeparation
    ellipticDiscreteTraceSeparation.{u, u, max uV uV', uV'}

end Langlands.BaseChange
