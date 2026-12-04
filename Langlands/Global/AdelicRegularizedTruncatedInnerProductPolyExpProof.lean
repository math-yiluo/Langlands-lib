import Langlands.Global.AdelicRegularizedTruncatedInnerProductPolyExpReduction
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpProof
import Langlands.Global.AdelicRelativeTruncationRapidDecayProof

/-! # Lapid's regularized integrals are polynomial exponential in `T`

The proof of Lemma 5 (2) applies the reduction to formula (11) on the Levi
quotients and to the rapid decay of relatively truncated forms. -/

set_option autoImplicit false

namespace Langlands.Global

/-- **Lapid 2011, Lemma 5 (2), p. 321.** The regularized integrals
`I_P(φ, ψ, τ̂_P, T, ω)` exist off finitely many affine hyperplanes in `ω` and
are polynomial exponential in `T` in the range of the statement. -/
theorem regularizedTruncatedInnerProductPolyExp :
    RegularizedTruncatedInnerProductPolyExpStatement :=
  regularizedTruncatedInnerProductPolyExp_of_relative relativeTruncatedInnerProductPolyExp
    relativeTruncationRapidDecay

end Langlands.Global
