import Langlands.Covering.KazhdanPatterson.KPExceptionalStarFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationStatement

/-!
# Reduction of the exceptional factorization to the second realization

The factorization `KPExceptionalLongIntertwinerFactorizationStatement` of the long intertwining
integral of Kazhdan and Patterson near an exceptional point (§II.1, p. 110; §I.2, pp. 62–63) is
reached in two steps: the factorization in the second realization `𝓕_*` of the sections
(`KPExceptionalStarFactorizationStatement`), and the passage back to the first realization `𝓕₀`
by the inverse of the realization map, a sum over the rational diagonal torus (p. 109,
`KPStarInverseTransferStatement`). This module states that these two statements imply the
factorization (`KPExceptionalLongIntertwinerFactorizationReductionStatement`). It does not prove
the implication.
-/

namespace Langlands.KazhdanPatterson

universe u

/-- The factorization of the long intertwining integral near an exceptional point in the second
realization (`KPExceptionalStarFactorizationStatement`) and the inversion formulas of p. 109 for
the realization through a maximal abelian subgroup (`KPStarInverseTransferStatement`) imply the
factorization `KPExceptionalLongIntertwinerFactorizationStatement`, at one universe `u`. -/
def KPExceptionalLongIntertwinerFactorizationReductionStatement : Prop :=
  KPExceptionalStarFactorizationStatement.{u} → KPStarInverseTransferStatement.{u} →
    KPExceptionalLongIntertwinerFactorizationStatement.{u}

end Langlands.KazhdanPatterson
