import Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSum
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # Lapid's Lemma 5 (1): the alternating sum of regularized truncated inner products

The proof of `RegularizedTruncatedInnerProductAlternatingSumStatement`:
`ArthurTruncation.regularizedTruncatedInnerProductAlternatingSum_of_rapidDecay` applied to the
rapid decay of relative truncations, `relativeTruncationRapidDecay`. -/

namespace Langlands.Global

/-- **Lapid 2011, Lemma 5 (1) (p.321).** Beyond a threshold, at every parameter at which all the
`I_P(φ_P, ψ_P, τ̂_P, T, ·)` have a value, their alternating sum over the standard parabolic
subgroups `P` is `∫_{G(F) \ G(𝔸)¹} Λ^T φ · conj(Λ^T ψ)`. -/
theorem regularizedTruncatedInnerProductAlternatingSum :
    RegularizedTruncatedInnerProductAlternatingSumStatement :=
  ArthurTruncation.regularizedTruncatedInnerProductAlternatingSum_of_rapidDecay
    relativeTruncationRapidDecay

end Langlands.Global
