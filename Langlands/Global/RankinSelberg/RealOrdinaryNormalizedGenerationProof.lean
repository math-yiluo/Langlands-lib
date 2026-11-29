import Langlands.Global.RankinSelberg.RealGaussianRowsDense
import Langlands.Global.RankinSelberg.RealOrdinaryEqualPolynomial
import Langlands.Global.RankinSelberg.RealOrdinaryGenerationAssembly
import Langlands.Global.RankinSelberg.RealOrdinaryNormalizedContinuationProof

/-! # Ordinary normalized generation over the real field -/

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal

/-- The prescribed real ordinary Rankin–Selberg tests give pointwise covering
normalizations and the finite sums at unit additive scales in equal and adjacent
ranks. -/
theorem realOrdinaryNormalizedGeneration : RealOrdinaryNormalizedGenerationStatement :=
  realOrdinaryGenerationAssembly realOrdinaryNormalizedContinuation
    RealGodement.realCharacterOrdinaryPolynomial
    (fun r => realPolynomialGaussianRowsDense r Real.pi Real.pi_pos)

end Langlands.Global.RankinSelbergGlobal
