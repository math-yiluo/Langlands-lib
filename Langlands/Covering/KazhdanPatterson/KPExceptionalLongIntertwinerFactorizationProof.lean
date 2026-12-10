import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationReductionProof
import Langlands.Covering.KazhdanPatterson.KPStarInverseTransferProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalStarFactorizationProof

/-!
# Proof of the factorization of the long intertwining integral near an exceptional point

This module proves `KPExceptionalLongIntertwinerFactorizationStatement`, the factorization of
the long intertwining integral of Kazhdan and Patterson near an exceptional point (§II.1, p. 110;
§I.2, pp. 62–63). The reduction `kpExceptionalLongIntertwinerFactorizationStatement_of_star`
derives it from the factorization in the second realization
(`kpExceptionalStarFactorization`, a proof of `KPExceptionalStarFactorizationStatement`) and
the inversion formulas of p. 109
(`kpStarInverseTransfer`, a proof of `KPStarInverseTransferStatement`).
-/

namespace Langlands.KazhdanPatterson

universe u

/-- The factorization of the long intertwining integral near an exceptional point
(Kazhdan–Patterson §II.1, p. 110): the reduction to the second realization applied to the
factorization there and to the inversion formulas of p. 109. -/
theorem kpExceptionalLongIntertwinerFactorization :
    KPExceptionalLongIntertwinerFactorizationStatement.{u} :=
  kpExceptionalLongIntertwinerFactorizationStatement_of_star kpExceptionalStarFactorization.{u}
    kpStarInverseTransfer.{u}

end Langlands.KazhdanPatterson
