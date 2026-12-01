import Langlands.Correspondence.HenniartCandidateBaseChangeReductionStatement
import Langlands.Correspondence.HenniartCandidateCompatibleInjectionsReductionProof
import Langlands.Correspondence.HenniartNumericalDescentProof
import Langlands.Correspondence.HenniartSupercuspidalConductorReductionProof
import Langlands.Representation.Conductor.SupercuspidalPadicConductorExponentProof

/-!
# Proof of Henniart's route with the candidate compatible with cyclic base change

Candidate existence with its compatibility with cyclic base change of prime
degree, (I1), (LD), the supercuspidal twist Swan bound and the existence of
Artin conductors imply the supercuspidal correspondence. The proof composes
three theorems of the Library: the candidate gives input (I4), the conditional
descent gives numerical surjectivity, and Henniart's reduction with the
conductor theorem for supercuspidal representations of p-adic fields gives the
correspondence. The field, Weil-carrier and representation universes are
independent.
-/

namespace Langlands.Henniart

universe uK uW uV

/-- Candidate existence with the compatibility of the candidate with cyclic base
change of prime degree, (I1), (LD), the supercuspidal twist Swan bound and the
existence of Artin conductors imply the supercuspidal correspondence. -/
theorem supercuspidalCorrespondenceHenniartCandidateBaseChange :
    SupercuspidalCorrespondenceHenniartCandidateBaseChangeStatement.{uK, uW, uV} := by
  intro hCE hBC hI1 hLD hTS hWA
  have hI4 := candidateCompatibleNumericalInjectionsReduction hCE hBC
  exact Extension.supercuspidalCorrespondenceHenniartSupercuspidalConductor hCE
    (numericalDescent hI1 hLD hI4 hTS hWA).2.1 Conductor.supercuspidalPadicConductorExponent

end Langlands.Henniart
