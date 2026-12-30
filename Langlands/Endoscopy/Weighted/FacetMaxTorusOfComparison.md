# Paired maximal apartments from normalizer comparison

`FacetMaxTorusOfComparisonStatement` isolates two sufficient inputs for `FacetMaxTorusStatement`. It assumes tame conjugacy to a prescribed rational maximal torus in each ground field, as in `FacetTameConjugacyStatement`. It also assumes `FacetNormalizerComparisonStatement` in each order of the two ground field universes. The conclusion requires paired conjugators in both directions and a common transport on the new charts with both apartments maximal.

The implication is internal. A conjugator in a simply connected derived cover yields a normalizer cocycle by taking its coboundary. The twisted comparison is designed to transfer such a cocycle, and the vanishing of local simply connected first cohomology allows recovery of a conjugator. The two orders allow starting with the larger split rank. The common transport after recharting then gives the same rank of invariant directions on the two sides.
