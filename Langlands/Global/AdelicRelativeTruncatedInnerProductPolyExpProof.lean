import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpReduction
import Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpProof
import Langlands.Global.AdelicRelativeTruncationProjectionPairingProof

/-! # Lapid's formula (11) on the Levi quotients

For a standard parabolic subgroup `Q` and automorphic forms `φ`, `ψ` on the level of `Q`, the inner
product on `M_Q(F) \ M_Q(𝔸)¹` of the relative truncations `Λ^{T,Q} φ` and `Λ^{T,Q} ψ` is a
polynomial exponential function of `T` beyond a threshold (Lapid 2011, formula (11), p.321, on the
Levi subgroup `M_Q`).

* `relativeTruncatedInnerProductPolyExp`: the proposition
  `RelativeTruncatedInnerProductPolyExpStatement`, obtained by applying
  `relativeTruncatedInnerProductPolyExp_of_linearPairing` to the projection pairing
  `relativeTruncationProjectionPairing` and to `relativeTruncatedLinearPairingPolyExp`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Lapid's formula (11) on the Levi quotients `M_Q(F) \ M_Q(𝔸)¹`. -/
theorem relativeTruncatedInnerProductPolyExp : RelativeTruncatedInnerProductPolyExpStatement :=
  relativeTruncatedInnerProductPolyExp_of_linearPairing relativeTruncationProjectionPairing
    relativeTruncatedLinearPairingPolyExp

end Langlands.Global
