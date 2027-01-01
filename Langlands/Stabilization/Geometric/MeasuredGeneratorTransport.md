# Measured orbital transport on added tests

`ProductLevels.Changes.Reindex` in `WeylGeneratorRows`
compares the ordinary orbital coordinates used to transport an unramified
transfer row, as in Arthur, *A stable trace formula I*, §8, (8.1).
This module derives the two comparisons from a change of variables on
centralizer quotients. The choice of product generators is the one in
`WeylProductLevels`.

## Finite tests

`LinearRows.PairData.FiniteTests` requires membership in the finite Hecke
space for all source generators and every target generator. In the direct
case the generators on each side are inclusions of finite Hecke tests.
In the proper case `ProperLift.finiteTests` eliminates the lift to its
realized level. The two components of `finiteLift` are insertions of the
chosen local tests and of their local matches. All infinite places belong
to the original set, so `LocalLabels.inserted_mem` applies to each side.
`ProductLevels.finiteTargets` also transports the assertion through the
equality of original place sets at a Levi.

## Changes of variables

For an ordinary bounded class with a `MeasuredClass` realization, `point`
maps the quotient by the centralizer to the conjugacy orbit in its
component. `eval` moves the normalization scalar inside the integral and
identifies the integrand on coset representatives. For two realizations
$m,n$, `MeasuredClass.Matches` asks for a measurable equivalence $e$ that
preserves their quotient measures. For each test index $i$ it requires

$$
 s_m f_i(\operatorname{point}_m(q)) =
 s_n g_i(\operatorname{point}_n(e(q)))
$$

almost everywhere for the first measure. The equivalence is common to the
whole family, while the exceptional set may depend on $i$. `Matches.equal`
uses measure preservation and almost everywhere equality to equate the two
integrals for finite Hecke tests.

`Changes.Transport` uses one map from the generator indices of a product
position to those at the reference position. For the sources the classes
are paired by `OrbitalAction.atPosition`. For each visible reference label
both target families are pulled to a common presentation. `TargetTransport`
requires these two changes to preserve finite Hecke tests and uses the
same measured realization on the two sides at each bounded class of that
presentation. `reindex_of_transport` applies the integral comparison in
both settings to obtain `Reindex`. The index map, preservation of finite
tests under the extra maps, common measures and quotient comparisons are
hypotheses of this implication.
