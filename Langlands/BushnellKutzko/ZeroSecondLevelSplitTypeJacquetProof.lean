import Langlands.BushnellKutzko.BetaExtensionProof
import Langlands.BushnellKutzko.MaximalOrderBetaExtensionProof
import Langlands.BushnellKutzko.NestedBetaExtensionInductionProof
import Langlands.BushnellKutzko.NestedBetaExtensionTransferProof
import Langlands.BushnellKutzko.SplitTypeJacquet.Reduction

/-! # Jacquet nonvanishing from a split type of level `(x, 0)` -/

namespace Langlands.BushnellKutzko

universe uF uπ uρ

/-- **BK93 (8.3.3), nonvanishing.** An irreducible admissible smooth representation of
`GL_n(F)` containing a split type of level `(x, 0)`, `x ≥ 0`, has a nonzero Jacquet module
along a conjugate of the unipotent radical of a proper standard block parabolic. -/
theorem zeroSecondLevelSplitTypeJacquet :
    ZeroSecondLevelSplitTypeJacquetStatement.{uF, uπ, uρ} :=
  SplitTypeJacquet.zeroSecondLevelSplitTypeJacquet_of maximalOrderBetaExtension
    (SplitTypeJacquet.betaExtensionDeterminantComparison_of betaExtension)
    nestedBetaExtensionInduction nestedBetaExtensionTransfer

end Langlands.BushnellKutzko
