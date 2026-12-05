import Langlands.JacquetLanglands.DivisionEllipticCompletenessReduction
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityProof

/-! # Proof of the completeness of division characters against square-integrable characters -/

namespace Langlands.JacquetLanglands

universe u uV uW

/-- Completeness of the characters of `Dˣ` tested on the transferred character of an irreducible
square-integrable representation of `GL_n(F)`, by applying the finite-level reduction
`divisionEllipticCompleteness_of_orthogonality` to `divisionEllipticOrthogonality`. -/
theorem divisionEllipticCompleteness : DivisionEllipticCompletenessStatement.{u, uV, uW} :=
  divisionEllipticCompleteness_of_orthogonality divisionEllipticOrthogonality.{u, uV}

end Langlands.JacquetLanglands
