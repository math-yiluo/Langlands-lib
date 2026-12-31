# Stable nullity from measured comparisons on the original places

The comparison of regular orbital sums after transfer in Arthur, *A stable trace formula I*, §1 pp. 17–21, §4 p. 64 and §10 pp. 139–140, motivates the following criterion on the original set of places.

For a joint test on each side, `PairedAt` asks for two paths to the same ambient test on the designated components, with the product law on pairs of matching points. `Paired` asks for a permutation of the components represented in a given system of lifts and this comparison whenever the chosen local arguments lie over both specified points. The comparison data may depend on the component. Only the full tests are cut into components.

`stable_sum_of_paired` constructs arguments lying over every chosen point simultaneously. On each piece the product law implies `Factors.Match`, including when a matching row is empty. Summing the pieces with the Haar normalization of the original basis gives equality on the whole regular stable class.

`comparisonSpan` adds the stably null subspace to the span of these differences for a fixed row. `mem_comparisonSpan` allows changing both representatives by stably null tests. By linearity the whole span belongs to the kernel of that row. In `null_of_comparisons` one can use a different decomposition on every row in a set of regular classes. At every omitted row an `Approximation` is required, with continuity of the weighted sums and nonzero weight at that row. This extends vanishing to all regular classes, so the regular normalization gives stable nullity. `null_of_comparison_span` applies the argument to two linear maps on the span of an input family, by taking the inverse image of each row's submodule under their difference.

The criterion requires a regular normalization compatible with the chosen Haar family. It does not supply the paths, their arithmetic product identity, or the approximation charts.
