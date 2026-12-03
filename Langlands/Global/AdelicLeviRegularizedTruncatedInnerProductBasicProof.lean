import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasicReduction
import Langlands.Global.AdelicLeviTwistedPairingConvergence
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # Basic properties of the regularized Levi integral -/

namespace Langlands.Global

/-- Common convergence for finite families follows from relative truncation rapid decay.
The continuation lemmas then give the basic properties of the regularized Levi integral. -/
theorem leviRegularizedTruncatedInnerProductBasic : LeviRegularizedTruncatedInnerProductBasicStatement :=
  leviRegularizedTruncatedInnerProductBasic_of_commonConvergence
    (ArthurTruncation.leviTwistedTruncatedInnerProductCommonConvergence_of_rapidDecay
      relativeTruncationRapidDecay)

end Langlands.Global
