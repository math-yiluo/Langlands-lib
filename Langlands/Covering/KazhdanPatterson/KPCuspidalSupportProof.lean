import Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderProof

/-! # Cuspidal support for genuine irreducible representations of covers of `GL_r`

Kaplan–Lapid–Zou, Proposition 5.6. -/

namespace Langlands.KazhdanPatterson

universe u

/-- Every genuine irreducible representation of a cover of `GL_r` has a genuine quasicuspidal
inducing datum, unique up to association, and association of such data is equivalent to equality
of Jordan–Hölder factors, to a common irreducible subquotient and to a nonzero intertwiner. -/
theorem kpCuspidalSupport : KPCuspidalSupportStatement.{u} :=
  kpCuspidalSupport_of_leviTheory kpLeviParabolicGeometry kpLeviCuspidalTheory
    kpLeviCuspidalJordanHolder

end Langlands.KazhdanPatterson
