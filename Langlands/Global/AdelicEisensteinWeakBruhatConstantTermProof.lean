import Langlands.Global.AdelicEisensteinFullSourceBruhatContinuation
import Langlands.Global.AdelicEisensteinProperSourceBruhatExponentProof
import Langlands.Global.AdelicEisensteinImaginaryConstantTermProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionProof
import Langlands.Global.AdelicEisensteinWeakBruhatReduction

/-! # The weak Bruhat constant-term formula for Eisenstein series

Proof of `EisensteinWeakBruhatConstantTermStatement` (Delorme 2023, (4.3)) from the reduction
`eisensteinWeakBruhatReduction` and the proofs of its four premises. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Weak Bruhat constant-term formula** (Delorme 2023, (4.3)). The reduction
`eisensteinWeakBruhatReduction` is applied to the continuation of the full-source Bruhat
summands, the nonunitary exponent expansion of the proper-source summands, the meromorphy and
imaginary automorphy of the constant term, and the finite exponent decomposition of automorphic
functions on parabolic quotients. -/
theorem eisensteinWeakBruhatConstantTerm : EisensteinWeakBruhatConstantTermStatement :=
  eisensteinWeakBruhatReduction eisensteinFullSourceBruhatContinuation
    eisensteinProperSourceBruhatExponent eisensteinImaginaryConstantTerm
    automorphicExponentDecomposition.{0}

end Langlands.Global
