import Langlands.BaseChange.EllipticCharacterOrthogonalityReduction
import Langlands.BaseChange.EllipticCoefficientTraceProof
import Langlands.BaseChange.EllipticOrbitalCoefficientProof
import Langlands.BaseChange.EllipticWeylIntegration

/-! # Elliptic character orthogonality for `GL_n` -/

namespace Langlands.BaseChange

/-- Clozel's elliptic character orthogonality for `GL_n` with one quotient measure
for all pairs of irreducible square-integrable representations. -/
theorem ellipticCharacterOrthogonality.{u, uV} :
    EllipticCharacterOrthogonalityStatement.{u, uV} :=
  ellipticCharacterOrthogonalityReduction ellipticOrbitalCoefficient ellipticWeylIntegration
    ellipticCoefficientTrace

end Langlands.BaseChange
