# Integrating the continued Eisenstein series

`kpEisensteinProjectedContinuation` applies to one section finite under the archimedean compact subgroup. It assumes the scalar meromorphic continuation and pointwise analytic normalization for that section. It proves continuity of the normalized value and gives meromorphic continuation, normalized limit, and an expansion in the chamber of convergence for every weighted integral along a continuous map from a compact space.

Use the smooth general linear group and a positive-dimensional closed matrix embedding to apply `isKPFrechetMeromorphic_of_compactFiniteSection`. The uniform growth estimates in `exists_uniformDenominator_of_frechet` then supply common denominators with bounds on compact sets. Apply `compactAverage_continuation` to deduce the assertions about continuation and normalization.

For the expansion, `hasSummableBorelMajorants_flatBorelFamily` supplies a summable bound over the compact image of the map. The integral of the absolute value of each weighted term is at most the corresponding bound times the integral of the absolute weight. Thus `integral_tsum_of_summable_integral_norm` allows termwise integration of the Eisenstein sum.
