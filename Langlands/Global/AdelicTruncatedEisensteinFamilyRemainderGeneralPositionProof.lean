import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionReduction
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingProof
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicProof
import Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSumProof
import Langlands.Global.AdelicRegularizedTruncatedInnerProductPolyExpProof
import Langlands.Analysis.PolynomialExponentialLimitProof

namespace Langlands.Global

/-- The remainder `J(T) - M(T)` in general position has a polynomial exponential expression
with uniformly bounded imaginary parts and degree budget (Lapid 2011, §7, pp. 323–324). -/
theorem localTruncatedEisensteinFamilyRemainderGeneralPosition :
    LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement :=
  localTruncatedEisensteinFamilyRemainderGeneralPositionReduction
    Langlands.Analysis.polynomialExponentialLimit
    regularizedTruncatedInnerProductBasic
    regularizedTruncatedInnerProductAlternatingSum
    regularizedTruncatedInnerProductPolyExp
    localTruncatedEisensteinFamilyMainTermSplitting

end Langlands.Global
