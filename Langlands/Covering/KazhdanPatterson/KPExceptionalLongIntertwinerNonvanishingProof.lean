import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationProof

/-!
# Proof of the nonvanishing of the normalized long intertwining operator at an exceptional point

This module proves `KPExceptionalLongIntertwinerNonvanishingStatement`: at an exceptional point
the normalized long intertwining operator `Ĩ_{w₀}(·, ω)` of Kazhdan and Patterson does not vanish
(§II.1, pp. 110–114; §II.2, p. 118). The reduction
`kpExceptionalLongIntertwinerNonvanishingReduction` derives it from the factorization of the long
intertwining integral near that point (`KPExceptionalLongIntertwinerFactorizationStatement`),
which `kpExceptionalLongIntertwinerFactorization` proves.
-/

namespace Langlands.KazhdanPatterson

universe u

/-- The normalized long intertwining operator of Kazhdan–Patterson does not vanish at an
exceptional point (§II.1, pp. 110–114; §II.2, p. 118): the reduction to the factorization of the
long intertwining integral, applied to the proof of that factorization. -/
theorem kpExceptionalLongIntertwinerNonvanishing :
    KPExceptionalLongIntertwinerNonvanishingStatement.{u} :=
  kpExceptionalLongIntertwinerNonvanishingReduction kpExceptionalLongIntertwinerFactorization.{u}

end Langlands.KazhdanPatterson
