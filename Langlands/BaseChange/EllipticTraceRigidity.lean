import Langlands.BaseChange.EllipticTraceDeterminationReduction
import Langlands.BaseChange.EllipticTraceRigidityReduction
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof

/-! # Rigidity of characters on the regular elliptic set -/

namespace Langlands.BaseChange

/-- A nonzero proportionality of traces on regular elliptic tests with determinants in `H`
identifies the irreducible admissible representation with a determinant twist of the
supercuspidal reference by a character trivial on `H`. -/
theorem ellipticTraceRigidity.{u, uV, uW} : EllipticTraceRigidityStatement.{u, uV, uW} :=
  ellipticTraceRigidityFromDetermination.{u, uV, uW}
    (ellipticTraceDeterminationFromLocalIntegrability.{u, u, max uV uW}
      (characterLocalIntegrability_of_twisted.{u, max uV uW}
        twistedCharacterLocalIntegrability.{u, u, max uV uW}))

end Langlands.BaseChange
