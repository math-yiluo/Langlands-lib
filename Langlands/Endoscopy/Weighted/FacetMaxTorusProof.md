# Paired conjugators to maximal split apartments

`facetMaxTorus` applies `facetMaxTorusOfComparison` from `FacetMaxTorusReduction`. It supplies `facetTameConjugacy` separately for each ground field and `facetNormalizerComparison` in the two possible orders of the ground fields.

The reduction starts on a side of greater or equal split rank. Single-field tame conjugacy moves its chart torus to a rational maximal torus containing a maximal split torus. The coboundary of the conjugator on the simply connected derived cover gives a tame cocycle. The normalizer comparison transfers the cocycle with its correction term. Vanishing of the local first cohomology of the second simply connected cover gives the second conjugator. Pairing the projected values and their inverses gives the two required directions of transport after conjugation.

The recharted groups have a common transport. The invariant directions for this transport have rank at least the larger split rank by maximality on the initial side. The converse rank criterion in `FacetMaxApartmentRank` gives maximality on the other side as well.
