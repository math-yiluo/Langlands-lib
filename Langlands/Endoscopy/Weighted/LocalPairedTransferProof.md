# From ordinary local comparisons to the paired identity

`localPairedTransfer` proves `LocalPairedTransferStatement`. The comparison
uses the common real frame at each node across the two fields. It compares
each group separately across fields, so the construction needs no bijection
of ordinary classes between the two groups.

`LocalInducedModels.comparison` writes both towers as realizations of one
induced diagram. At every node the restriction identifies the character
lattices, so the original rank bound still applies. The realization gives
standard compact measures on the specified local families.

For matching integral parameters, `RegularParameter.Matches.common_lift`
gives toral representatives with one graded label. The centralizer
hypotheses give ordinary charts, which `conjugateToralChart` lets us equip
with that label. The Weyl order is invertible by `WaldspurgerGood`. In each
field `labelledTorusIndex` computes the index of the positive subgroup in
the maximal compact as the same `labelIndex`.

Apply `LabelledChart.compared` to these charts. `labelLatticeAction`
supplies the two reconstructions. The trivial character gives constant
weight one by `evaluates_one`. The ordinary kernel hypotheses and
quasi-splitness let `Evaluates.presents` express these weights on lifts in
the Levi coroot lattice. On a common lift, weighted facet independence
compares the two terms using their respective hyperspecial masses. Twice
applying `LieSumData.facetTerm_eq` on the second field replaces its mass
with the first field's mass, since each positive factor cancels against
the reciprocal in the test function. This supplies the ordinary comparison.

For support, `LocalLieFamily.supported` applies the given toral integrality
test in each field separately. `inducedLieTower` assembles the node
comparisons and support tests along the stable recursion.

`localPairedTransfer` extracts `WaldspurgerGood` for the maximum of the two
ranks from `pairedPrimeBound_conditions`. Applying the preceding argument to
each of the two groups gives the ordinary comparisons and support on both
sides. The graph matching and simultaneous scaling now follow from
`pairedTransfer`. Its two implications from the integral identity use support
on the respective destination towers, and its equivalence uses both.
