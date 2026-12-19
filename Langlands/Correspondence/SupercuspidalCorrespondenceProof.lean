import Langlands.Correspondence.HenniartSupercuspidalConductorReductionProof
import Langlands.Representation.Conductor.SupercuspidalPadicConductorExponentProof
import Langlands.Correspondence.HenniartCandidateExistenceProof
import Langlands.Correspondence.HenniartNumericalSurjectivityProof

/-!
# The supercuspidal local Langlands correspondence for `GL_n` over p-adic fields: proof

Henniart (2000), Théorème 1.1. The reduction
`Langlands.Henniart.Extension.supercuspidalCorrespondenceHenniartSupercuspidalConductor`
derives `SupercuspidalCorrespondenceStatement` from three theorems:

* candidate existence, `Langlands.Henniart.candidateExistence` (Henniart 2000, Théorème 3.1);
* numerical surjectivity, `Langlands.Henniart.numericalSurjectivity`
  (Henniart 1988, Théorème 1.2);
* the conductor exponent of supercuspidal representations,
  `Langlands.Conductor.supercuspidalPadicConductorExponent`.
-/

set_option autoImplicit false

namespace Langlands.Correspondence

universe uF uP uA

/-- **The supercuspidal local Langlands correspondence for `GL_n`** (Harris–Taylor 2001,
Henniart 2000): for every prime `p`, every p-adic field `F` and every positive rank, a unique
family of rankwise bijections between continuous irreducible Weil classes and supercuspidal
`GL_n(F)` classes with Henniart's compatibilities, at independent field, parameter-carrier
and representation-carrier universes. -/
theorem supercuspidalCorrespondence : SupercuspidalCorrespondenceStatement.{uF, uP, uA} :=
  Langlands.Henniart.Extension.supercuspidalCorrespondenceHenniartSupercuspidalConductor
    Langlands.Henniart.candidateExistence.{uF, uP, uA, uP, uF}
    Langlands.Henniart.numericalSurjectivity.{uF, uP, uA}
    Langlands.Conductor.supercuspidalPadicConductorExponent.{uF, uA}

end Langlands.Correspondence
