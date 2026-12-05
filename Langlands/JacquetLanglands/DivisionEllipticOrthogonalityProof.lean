import Langlands.BaseChange.EllipticCoefficientTraceProof
import Langlands.BaseChange.EllipticOrbitalCoefficientProof
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityReduction

namespace Langlands.JacquetLanglands

/-- The product of two transported elliptic characters, with conjugation on the second,
is integrable on the division central quotient. Its integral is the total Haar mass for
equivalent representations and zero otherwise. -/
theorem divisionEllipticOrthogonality.{u, uV} : DivisionEllipticOrthogonalityStatement.{u, uV} :=
  divisionEllipticOrthogonality_of_splitCoefficients
    BaseChange.ellipticOrbitalCoefficient.{u, uV} BaseChange.ellipticCoefficientTrace.{u, uV}

end Langlands.JacquetLanglands
