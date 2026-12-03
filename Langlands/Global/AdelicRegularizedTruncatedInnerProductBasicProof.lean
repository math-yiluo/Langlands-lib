import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicReduction
import Langlands.Global.AdelicTwistedPairingConvergence
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # Basic properties of Lapid's regularized truncated inner products

The proof of `RegularizedTruncatedInnerProductBasicStatement`: the common convergence of the
twisted integrals follows from the rapid decay of relative truncations
(`twistedTruncatedInnerProductCommonConvergence_of_rapidDecay` applied to
`relativeTruncationRapidDecay`), and the basic properties follow from the common convergence
(`regularizedTruncatedInnerProductBasic_of_commonConvergence`). -/

namespace Langlands.Global

/-- **Basic properties of `I_P` (Lapid 2011, §5.2, pp. 320–321).** For every truncation parameter
`T`, continuation values are unique, the set of parameters with a value is open in every complex
linear coordinate system, and the regularized value is holomorphic there. If the continuation
has a value somewhere, it takes the value of the twisted integral on every coordinate-open set
of absolute convergence. Beyond a threshold for `T`, if every input pair `φ_a`, `ψ_b` has a value
`v_{ab}` at `ω₀`, the two linear combinations have value `∑_{a,b} c_a conj(d_b) v_{ab}` at `ω₀`. -/
theorem regularizedTruncatedInnerProductBasic : RegularizedTruncatedInnerProductBasicStatement :=
  regularizedTruncatedInnerProductBasic_of_commonConvergence
    (ArthurTruncation.twistedTruncatedInnerProductCommonConvergence_of_rapidDecay
      relativeTruncationRapidDecay)

end Langlands.Global
