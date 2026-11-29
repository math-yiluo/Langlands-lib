import Langlands.Representation.CuspidalSupport.SupercuspidalInductionLengthReduction
import Langlands.Representation.CuspidalSupport.InducedProgeneratorIndependenceProof
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof

/-! # Renard VI.10.3, Corollary: the length of supercuspidal induction -/

namespace Langlands.Aubert.General.RepresentedParabolic

open Langlands.CuspidalSupport

universe u v

/-- The length of normalized induction of an irreducible supercuspidal is at
most the number of inertial stabilizer double cosets. If there is at most one
such coset, the induction is irreducible. -/
theorem supercuspidalInductionLength : SupercuspidalInductionLengthStatement.{u, v} :=
  supercuspidalInductionLength_of_admissibility inducedProgeneratorIndependence
    rationalPointsIrreducibleAdmissible leviInductionNoSupercuspidalSubquotient

end Langlands.Aubert.General.RepresentedParabolic
