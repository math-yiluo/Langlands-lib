import Langlands.BaseChange.EllipticCoefficientTraceProof
import Langlands.BaseChange.EllipticOrbitalCoefficientProof
import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransferProof
import Langlands.JacquetLanglands.SquareIntegrableTransferReduction

namespace Langlands.JacquetLanglands

/-- Every irreducible square-integrable smooth representation of `GL_n(F)` over a
characteristic-zero nonarchimedean local field has a Jacquet–Langlands partner on `Dˣ`
when the central division algebra `D` has dimension `n ^ 2` over `F`. -/
theorem squareIntegrableTransferExistence.{u, uV, uW} :
    SquareIntegrableTransferExistenceStatement.{u, uV, uW} :=
  squareIntegrableTransferExistence_of_splitCoefficients
    BaseChange.ellipticOrbitalCoefficient.{u, uV}
    BaseChange.ellipticCoefficientTrace.{u, uV}
    unitaryDivisionTransferExistence.{u, uV, uW}

end Langlands.JacquetLanglands
