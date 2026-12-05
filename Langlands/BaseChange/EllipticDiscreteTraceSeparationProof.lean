import Langlands.BaseChange.EllipticCharacterOrthogonalityProof
import Langlands.BaseChange.EllipticDiscreteTraceSeparationFromOrthogonality

/-! # Finite elliptic trace separation for `GL_n` -/

namespace Langlands.BaseChange

/-- Finite elliptic trace separation for irreducible admissible essentially
square-integrable representations of positive-rank `GL_n`, with independent
field, index, reference-carrier and family-carrier universes. -/
theorem ellipticDiscreteTraceSeparation.{u, uI, uV, uW} :
    EllipticDiscreteTraceSeparationStatement.{u, uI, uV, uW} :=
  ellipticDiscreteTraceSeparation_of_orthogonality ellipticCharacterOrthogonality.{u, max uV uW}

end Langlands.BaseChange
