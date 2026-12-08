import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergenceStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleJacquetFunctionalEquationStatement

/-!
# Theorem I.6.6 of Kazhdan–Patterson over `ℂ` from three subsidiary statements

`KPComplexJacquetFunctionalEquationReductionStatement` is the implication: Theorem I.6.6 of
Kazhdan–Patterson over `ℂ` (`KPComplexJacquetFunctionalEquationStatement`) follows from
the convergence and holomorphy of the intertwining integrals
(`KPComplexIntertwiningConvergenceStatement`, Proposition I.6.1), the entire continuation of
the Jacquet integral in each flat family (`KPComplexJacquetEntireContinuationStatement`) and
the functional equation for a simple reflection on some nonempty open set
(`KPComplexSimpleJacquetFunctionalEquationStatement`), for entire continuations given by
families of complex-linear forms on the functions `GL_r(ℂ) → ℂ`.

It asserts none of the four propositions, and this module does not prove the implication.
-/

namespace Langlands.KazhdanPatterson

/-- Theorem I.6.6 of Kazhdan–Patterson over `ℂ` follows from the convergence and holomorphy of
the intertwining integrals, the entire continuation of the Jacquet integral in each flat family,
and the functional equation for simple reflections and entire continuations (families of
complex-linear forms on the functions `GL_r(ℂ) → ℂ`). Only the implication is asserted. -/
def KPComplexJacquetFunctionalEquationReductionStatement : Prop :=
  KPComplexIntertwiningConvergenceStatement →
    KPComplexJacquetEntireContinuationStatement →
      KPComplexSimpleJacquetFunctionalEquationStatement →
        KPComplexJacquetFunctionalEquationStatement

end Langlands.KazhdanPatterson
