import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderPolyExpReduction
import Langlands.Analysis.PolynomialExponentialLimitProof
import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionProof
import Langlands.Global.AdelicTruncatedEisensteinFamilyL2ContinuityProof

namespace Langlands.Global

/-- The remainder `J(T) - M(T)` has a polynomial exponential expression with a
uniform exponent set and degree budget on compact parameter sets (Lapid 2011, §7). -/
theorem localTruncatedEisensteinFamilyRemainderPolyExp :
    LocalTruncatedEisensteinFamilyRemainderPolyExpStatement :=
  localTruncatedEisensteinFamilyRemainderPolyExpReductionStatement
    Langlands.Analysis.polynomialExponentialLimit
    localTruncatedEisensteinFamilyRemainderGeneralPosition
    localTruncatedEisensteinFamilyL2Continuity

end Langlands.Global
