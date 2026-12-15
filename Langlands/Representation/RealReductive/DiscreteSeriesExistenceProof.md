# Discrete series modulo the split component

`Langlands.RealReductive.discreteSeriesExistence` proves
`DiscreteSeriesExistenceStatement.{u, v, w} R` for a linear real reductive
group `G` of inner type. Write $S={}^0G$ for `R.zeroGroup`. For each Borel
structure and Haar measure on $S$, the existence of an irreducible discrete
series of `G` with continuous scalar split action is equivalent to the
existence of a compact Cartan in $S$. Every such representation has an
infinitesimal character on its Harish-Chandra module for `G`.

The proof applies `discreteSeriesConnectedReduction` with three theorems.

1. `compactCentreTempered` transfers unitarity on $S$ and the coefficient
   test under restriction. The reduction identifies the measure on the
   nested norm-one group by pullback of the given Haar measure. Scalar
   action of $A_G$ ensures irreducibility upon restriction to $S$. Conversely,
   projection $G=S\times A_G\to S$ extends a representation with trivial
   split character. On $S$ the square-integrability test can use all Hilbert
   coefficients. Finite-index restriction and induction then compare
   existence on $S$ and $S^\circ$, which have the same compact Cartan condition.
2. `compactCentreDerivedProduct` applies to $S^\circ$ because its centre is
   compact. The product with the connected centre compares both the Cartan
   condition and square-integrable existence with those of the derived group
   $D=[S^\circ,S^\circ]$, using a compatible Haar measure on $D$.
3. `semisimpleDiscreteSeriesExistence` supplies the criterion for the real
   reductive structure on $D$ given by this product. The product also gives
   connectedness, trivial Lie radical and finite centre for $D$.

For the last assertion of the statement the reduction uses
`discreteSeriesInfinitesimalCharacterReduction` with
`irreducibleAdmissibleCharacters`. The projected unitary action is irreducible
and hence admissible. It agrees with the original action on the maximal
compact, so admissibility transfers. The character theorem applies to the
original smooth `K`-finite vectors, even when the split character is nonunitary.

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, 2nd ed. (2000), II.5.1, printed p. 40, recalls the
semisimple criterion. The proof of II.5.4 and Lemma II.5.5, printed pp. 41–42,
use the central torus product and finite decomposition under restriction.
Wallach, *Real Reductive Groups I* (1988), Theorem 3.4.10, printed p. 85,
gives admissibility for irreducible unitary representations. The reduction
combines these arguments with the split action and measure comparisons above.
