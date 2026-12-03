import Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpReduction
import Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpProof
import Langlands.Global.AdelicNestedConstantTermExponentProof
import Langlands.Global.AdelicNestedExponentPairingProof

/-! # The pairing of a relative truncation with an untruncated form is polynomial exponential

For a standard parabolic subgroup `Q` and automorphic forms `φ`, `ψ` on the level of `Q`, the
pairing on `M_Q(F) \ M_Q(𝔸)¹` of `Λ^{T,Q} φ` with `ψ` is integrable and a polynomial exponential
function of `T` beyond a threshold (the linear form of Lapid 2011, formula (11), p.321; Arthur 1981,
*The trace formula in invariant form*, §2, pp.13–18).

* `relativeTruncatedLinearPairingPolyExp`: the proposition
  `RelativeTruncatedLinearPairingPolyExpStatement`, obtained by applying
  `relativeTruncatedLinearPairingPolyExp_of_gammaTerm` to `relativeTruncationGammaTermPolyExp`,
  `nestedConstantTermExponent` and `nestedExponentPairing`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- The pairing on `M_Q(F) \ M_Q(𝔸)¹` of `Λ^{T,Q} φ` with an untruncated `ψ` is integrable and
polynomial exponential in `T` beyond a threshold. -/
theorem relativeTruncatedLinearPairingPolyExp : RelativeTruncatedLinearPairingPolyExpStatement :=
  relativeTruncatedLinearPairingPolyExp_of_gammaTerm relativeTruncationGammaTermPolyExp
    nestedConstantTermExponent nestedExponentPairing

end Langlands.Global
