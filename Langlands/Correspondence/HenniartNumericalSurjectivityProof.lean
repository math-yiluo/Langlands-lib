import Langlands.Correspondence.HenniartCandidateBaseChangeCompatibilityProof
import Langlands.Correspondence.HenniartCandidateCompatibleInjectionsReductionProof
import Langlands.Correspondence.HenniartCandidateExistenceProof
import Langlands.Correspondence.HenniartGLUpperBoundProof
import Langlands.Correspondence.HenniartLadicTwistBijectionProof
import Langlands.Correspondence.HenniartLaumonDeligneFromFourier
import Langlands.Correspondence.HenniartNumericalDescentProof
import Langlands.Correspondence.HenniartTwistSwanProof
import Langlands.Correspondence.HenniartWeilArtinConductorExistenceProof

/-!
# Surjectivity in Henniart's numerical local Langlands theorem

Henniart (1988), Théorème 1.2, second assertion: every numerical injection is surjective.
The proof applies the numerical descent `numericalDescent` to its five inputs:

* the supercuspidal upper bound `supercuspidalStratumUpperBound`;
* the Laumon–Deligne count, which `laumonDeligneCount_of_ladicTwistBijection` derives from
  Laumon's twist-equivariant ℓ-adic rank shift `laumonLadicTwistBijection`;
* compatible numerical injections, which `candidateCompatibleNumericalInjectionsReduction`
  derives from candidate existence `candidateExistence` (at universes
  `.{uK, uW, uV, uW, uK}`) and the compatibility of the candidate with cyclic base change of
  prime degree `candidateBaseChangeCompatibility`;
* the twist bound on Swan conductors `supercuspidalTwistSwanBound`;
* the existence of Artin conductors `weilArtinConductorExistence`.

Surjectivity is the second component of the conclusion of `numericalDescent`.
-/

set_option autoImplicit false

namespace Langlands.Henniart

universe uK uW uV

/-- **Henniart (1988), Théorème 1.2, surjectivity**: every numerical injection is
surjective, at independent universe levels of the `p`-adic fields (`uK`), of the Weil
representation carriers (`uW`) and of the supercuspidal carriers (`uV`). -/
theorem numericalSurjectivity : NumericalSurjectivityStatement.{uK, uW, uV} :=
  (numericalDescent supercuspidalStratumUpperBound
    (laumonDeligneCount_of_ladicTwistBijection laumonLadicTwistBijection)
    (candidateCompatibleNumericalInjectionsReduction candidateExistence.{uK, uW, uV, uW, uK}
      candidateBaseChangeCompatibility.{uK, uW, uV})
    supercuspidalTwistSwanBound weilArtinConductorExistence).2.1

end Langlands.Henniart
