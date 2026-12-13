# Twisted spherical separation from the permuted grading of induction

`CyclicBorelAction.HasCanonicalGrading` asks that each canonical extension of a principal series admit a Jacquet grading with all Weyl labels and the actual permutation on the graded lines. It isolates the geometric input in the twisted formula of Labesse (1990), Proposition 7′.

`NormComparison.twistedSphericalSeparation_of_grading` derives twisted spherical separation from this hypothesis, the ordinary Jacquet statement, ordinary trace weights and spherical separation, and the geometric and measure hypotheses displayed in its signature. The argument works with an abstract Borel datum and norm comparison.

Norm invariance supplies the canonical action by inverse pullback. The Iwasawa decomposition ensures that the action fixes the level-fixed vectors. For every cyclic subquotient the ordinary result supplies admissibility and a labelling. `PrincipalSeriesTwistedTrace` then computes the trace using the cyclic action on the fixed generalized weights. With a permuted grading it also gives the fixed-label formula, including for the whole induction.

In the antidominant case ordinary separation gives an embedded spherical constituent. `PrincipalSeriesCyclicRestriction` restricts the canonical action to this constituent. The retained absolute stabilizer permits the coefficient transfer of `PrincipalSeriesFixedMultiplicity`. Every other irreducible cyclic subquotient inequivalent to the spherical constituent avoids the inducing character by ordinary separation.
