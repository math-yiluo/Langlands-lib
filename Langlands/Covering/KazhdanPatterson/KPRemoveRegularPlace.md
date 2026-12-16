# Removing a regular place from comparisons of matching tests

`KPTracePlace.removeRegularPlace` proves `RemoveRegularPlaceStatement`.
Given `RegularComparison P s`, it produces a normalized summable comparison
`Comparison P d` for the original linear representations at the finite family
of places $P$. This is a conditional reduction of the comparison problem.

In the hypothesis, `regularCoefficient` assigns the product of the twisted
linear traces to the source and a natural multiplicity times the product of
covering traces to each spectral index. For all families of matching pairs,
these coefficients satisfy the identities `HasKPRegularWeightComparison`
with fixed exponent multisets and positive degrees at an extra place.
The hypothesis includes Weyl Jacquet support, a spherical source and a common
product of powered tuple entries wherever both the coefficient and the
multiset are nonzero.

For a given family of tests the proof uses `integralDominatingPair` at each
place. The resulting comparison has integral spectral coefficients nonzero
wherever the given ones are nonzero. Applying `kpRegularIntegralWeights`
isolates the spherical terms with powered parameter equal to that of the
source. This selection is independent of the tests. Set all other
multiplicities to zero, expand the selected multiplicities into copies by
`kpTrace_hasSum_copies`, and apply `untwistComparison` to remove the
independent determinant twists. This argument adapts the isolation method
of `HasKPRegularProductComparison.isolate` to matching pairs with possibly
complex linear traces on the auxiliary family.
