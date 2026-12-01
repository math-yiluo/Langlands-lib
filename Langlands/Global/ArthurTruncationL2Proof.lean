import Langlands.Global.ArthurTruncationL2Reduction
import Langlands.Global.ArthurTruncationProjectionProof

/-! # Arthur truncation as an orthogonal projection on `L²`

Arthur 2005, §13, the paragraph after the proof of Proposition 13.1: `Λ^T` extends to an
orthogonal projection. The theorem `truncationProjection` proves the pointwise vanishing and
idempotence statement for a suitable maximal compact `K`, and
`truncationOrthogonalProjection_of_projection` derives the orthogonal projection extensions on
both actual quotients from it. -/

universe u

namespace Langlands.Global.ArthurTruncation

/-- **Arthur 2005, §13, after Proposition 13.1.** For one maximal compact Iwasawa subgroup `K`,
compatible with the positive torus of every Siegel setup, Arthur truncation extends to
orthogonal projections on `L²(G(F) \ G(𝔸_F)¹)` and on `L²(G(F) \ G(𝔸_F))` once every simple
relative root is large enough on the truncation parameter. -/
theorem truncationOrthogonalProjection : TruncationOrthogonalProjectionStatement.{u} :=
  truncationOrthogonalProjection_of_projection truncationProjection

end Langlands.Global.ArthurTruncation
