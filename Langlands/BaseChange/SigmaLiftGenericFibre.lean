import Langlands.BaseChange.SigmaLiftGenericFibreReduction
import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof

/-! # The generic fibre of local cyclic base change -/

namespace Langlands.BaseChange

/-- A generic representation with the same σ-lift as an essentially square-integrable
representation is its determinant twist by a character trivial on the field norms. -/
theorem sigmaLiftGenericFibre.{u, v, uV, uV', uW} :
    SigmaLiftGenericFibreStatement.{u, v, uV, uV', uW} :=
  sigmaLiftGenericFibreReduction
    ellipticDiscreteTraceSeparation.{u, u, max uV uV', uV'}
    ellipticDiscreteTraceSeparation.{u, u, uV, uV}

end Langlands.BaseChange
