import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationReduction
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergence
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationProof
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleJacquetFunctionalEquation

/-!
# Theorem I.6.6 of Kazhdan–Patterson over `ℂ`

This module proves `KPComplexJacquetFunctionalEquationStatement`, Theorem I.6.6 of Kazhdan and
Patterson, *Metaplectic forms*, for the principal series of `GL_r(ℂ)`
(`kpComplexJacquetFunctionalEquation`). The reduction `kpComplexJacquetFunctionalEquationReduction`
derives it from three statements, and the Library proves each of them:

* `kpComplexIntertwiningConvergence` proves `KPComplexIntertwiningConvergenceStatement`;
* `kpComplexJacquetEntireContinuation` proves `KPComplexJacquetEntireContinuationStatement`;
* `kpComplexSimpleJacquetFunctionalEquation` proves
  `KPComplexSimpleJacquetFunctionalEquationStatement`.
-/

namespace Langlands.KazhdanPatterson

/-- Theorem I.6.6 of Kazhdan–Patterson over `ℂ`: the functional equation of the Jacquet integral
under the intertwining integrals. -/
theorem kpComplexJacquetFunctionalEquation : KPComplexJacquetFunctionalEquationStatement :=
  kpComplexJacquetFunctionalEquationReduction kpComplexIntertwiningConvergence
    kpComplexJacquetEntireContinuation kpComplexSimpleJacquetFunctionalEquation

end Langlands.KazhdanPatterson
