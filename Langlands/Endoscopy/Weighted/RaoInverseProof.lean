import Langlands.Endoscopy.Weighted.RaoInverseReduction
import Langlands.Endoscopy.Weighted.FilteredInverseProof
import Langlands.Endoscopy.Weighted.WallPolynomialProof
import Langlands.Endoscopy.Weighted.RaoExponentialProof

/-! # Proof of the inversion of the radical substitution in the orbit chart -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

/-- The radical substitution in the orbit chart is inverted by vectors in the
wall algebra, with triangular outputs in every algebraic representation. -/
theorem raoInverse : RaoInverseStatement.{t} :=
  RaoInverse.raoInverse_of filteredInverse TorusCancellation.wallPolynomial raoExponential

end Langlands.Endoscopy.Weighted.Unramified
