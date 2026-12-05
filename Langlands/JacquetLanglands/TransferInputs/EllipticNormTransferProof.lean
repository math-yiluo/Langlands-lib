import Langlands.BaseChange.EllipticCoefficientTraceProof
import Langlands.BaseChange.EllipticOrbitalCoefficientProof
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityReduction
import Langlands.JacquetLanglands.TransferInputs.EllipticNormReduction

/-! # The elliptic norm of a square-integrable character on `Dˣ` -/

namespace Langlands.JacquetLanglands

universe u uV uW

/-- A finite expansion of a square-integrable character in pairwise inequivalent division
characters at corresponding regular elements has coefficient squared norms summing to one. -/
theorem ellipticNormTransfer : EllipticNormTransferStatement.{u, uV, uW} :=
  ellipticNormReduction
    (divisionEllipticOrthogonality_of_splitCoefficients
      BaseChange.ellipticOrbitalCoefficient BaseChange.ellipticCoefficientTrace)

end Langlands.JacquetLanglands
