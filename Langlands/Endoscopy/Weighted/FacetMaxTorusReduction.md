# From normalizer cocycles to maximal apartments

`facetMaxTorus_of_cocycle` is an internal reduction of `FacetMaxTorusStatement`. It takes `FacetTameConjugacyStatement` for either ground field, `FacetNormalizerCocycleStatement` in both orders and `FacetRechartStatement` in the original order as hypotheses.

## Building the pair

For the first chart, choose a maximal split torus and factor its inclusion through a maximal torus defined over the ground field. Choose simply connected derived covers of both groups. The tame conjugacy hypothesis supplies a wild-fixed point $a$ of the first cover whose projection $g$ conjugates the chart torus onto the chosen maximal torus on geometric points. The factorization of the split torus gives `MaxApartment` after recharting.

Form the cocycle $c_\sigma=a^{-1}\sigma(a)$. It is locally constant by local constancy of the Galois orbit of $a$ and trivial on the subgroup fixing the tame field. Its projection is $z_\sigma=g^{-1}\sigma(g)$. If $b$ is a chart torus point, $g b g^{-1}$ belongs to the chosen rational torus, so its Galois transform also belongs to that torus. Conjugating back shows that $z_\sigma\sigma(b)z_\sigma^{-1}$ is a chart torus point, as required for transfer.

Apply the cocycle transfer hypothesis. By `LocalDuality.simplyConnectedH1`, the transferred cocycle is cohomologous to the neutral one. Reading this equality from the neutral class to the transferred class writes its values as $a'^{-1}\sigma'(a')$. Triviality on the second wild subgroup gives wild invariance of $a'$. Projecting to $g'$ gives the required forward pair, and `Chart.pairedTransporters_inverse` converts the matching inverse values into the inverse pair in the new charts.

## Comparing ranks

Start this construction on the side of larger split rank, exchanging the pair back if necessary. Apply the rechart hypothesis to the identity restrictions. It produces a common transport $s$ for both new charts. The maximality already obtained bounds the larger split rank by the rank of the invariant directions of $s$. The smaller split rank satisfies the same bound, so `Chart.Realizes.maxApartment_iff` gives the remaining maximality.

## From a uniform comparison

`facetMaxTorusOfComparison` proves `FacetMaxTorusOfComparisonStatement`. Apply `facetNormalizerCocycle_of_comparison` from `FacetNormalizerCocycleReduction` to each of the two comparison hypotheses. Use the resulting cocycle transfers in the preceding argument, taking `facetRechart` from `FacetRechartProof` for the rechart step. The two single-field conjugacy assertions and the two comparisons are hypotheses of this implication.
