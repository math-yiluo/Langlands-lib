import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeBoundsProof
import Langlands.Global.AdelicSiegelSetupConjugacyProof
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound

/-! # The Siegel bound for weak constant terms on the Levi -/

namespace Langlands.Global

/-- The bound of Delorme 2023, Lemma 3.8(ii), on norm-one Siegel points of the Levi,
uniform under right multiplication by a compact set. -/
theorem weakConstantTermLeviSiegelBound : WeakConstantTermLeviSiegelBoundStatement :=
  weakConstantTermLeviSiegelBound_of_reduction logSquareIntegrableSiegelDerivativeBounds
    siegelSetupConjugacy

end Langlands.Global
