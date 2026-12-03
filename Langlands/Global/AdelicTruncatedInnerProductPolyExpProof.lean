import Langlands.Global.AdelicTruncatedInnerProductPolyExpReduction
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpProof

/-! # Lapid's formula (11) on `G(F) \ G(𝔸)¹`

For automorphic forms `φ`, `ψ` on `G(F) \ G(𝔸)`, the inner product on `G(F) \ G(𝔸)¹` of the
truncations `Λ^T φ` and `Λ^T ψ` is a polynomial exponential function of `T` beyond a threshold
(Lapid 2011, formula (11), p.321).

* `truncatedInnerProductPolyExp`: the proposition `TruncatedInnerProductPolyExpStatement`,
  obtained by applying `truncatedInnerProductPolyExp_of_relative` to
  `relativeTruncatedInnerProductPolyExp`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Lapid's formula (11) on `G(F) \ G(𝔸)¹`. -/
theorem truncatedInnerProductPolyExp : TruncatedInnerProductPolyExpStatement :=
  truncatedInnerProductPolyExp_of_relative relativeTruncatedInnerProductPolyExp

end Langlands.Global
