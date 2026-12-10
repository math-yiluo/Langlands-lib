import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFiniteGenerationStatement
import Langlands.Representation.RealReductive.NormalizedInductionAdmissibleStatement
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesCyclicVectorStatement
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesShiftStatement

/-! # Finite generation of minimal principal series from its analytic inputs -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Finite generation of minimal principal series reduces to three analytic inputs**
(Wallach 1988, Theorem 5.4.1 (1) with its proof in 5.4.2, printed pp. 149–150, and
Proposition 5.5.5, printed p. 155). The finite generation of the Harish-Chandra module of every
minimal principal series in inner type (`MinimalPrincipalSeriesFiniteGenerationStatement`)
follows from:

* the admissibility of normalized induction from a finite-dimensional representation
  (`NormalizedInductionAdmissibleStatement`);
* a smooth `K`-finite vector with dense `G`-span for exponents with `Re (ν - ρ)` strictly
  positive (`MinimalPrincipalSeriesCyclicVectorStatement`);
* the shift of the exponent into that region by tensoring with a finite-dimensional module
  (`MinimalPrincipalSeriesShiftStatement`).

All four statements are taken at the same universe parameters. -/
def MinimalPrincipalSeriesFiniteGenerationReductionStatement : Prop :=
  NormalizedInductionAdmissibleStatement.{u, v, w} →
    MinimalPrincipalSeriesCyclicVectorStatement.{u, v, w} →
      MinimalPrincipalSeriesShiftStatement.{u, v, w} →
        MinimalPrincipalSeriesFiniteGenerationStatement.{u, v, w}

end Langlands.RealReductive
