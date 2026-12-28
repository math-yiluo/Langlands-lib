# Smooth normalization and the split Whittaker equations

This is a conditional application to the archimedean split case of AGIKMS v3, Theorem 1.8.1. It combines the construction of smooth families from wall tests in `ArchimedeanSmoothSystem` with the split comparison for the measure and ground-field multiplier of §1.7.

## Smooth existence

Assume a split presentation and the `RealTrace` description at the target label $j$. By `RealTrace.ground_eq_entire_mul`, the ground product is the product of the entire pinned correction with the original spectral multiplier of the wall system. Indeed the trace identity gives the pinned product, `pinnedEntire_mul` gives its directional expression and `directionMultiplier_apply` specializes to the original source parameter at the base label. This also supplies the meromorphic domain for `RealTrace.splitData`, the integral data with the constructed split measure and the ground product.

`SplitPresentation.exists_matching` produces a smooth normalization for **any** integral data matching that measure and scalar. The proof applies `RootSpectrum.exists_smooth` to the wall tests for the initial root bases. On the original compact lift it multiplies by the entire pinned correction and by the constant product of the crossed wall scales. By `matches_roots`, this gives precisely the required matching condition relative to the root volume. `IntegralData.Matches.normalizes` then transports the smooth integral presentation. In particular `exists_smooth_split` uses the prescribed split data themselves. No Jacquet existence hypothesis is needed for these constructions.

## Whittaker comparison

Assume also cuspidal Jacquet existence, the indicated inducing datum and Levi symmetry. `matchingComparison` starts with the comparison for the family constructed in unit bases. Its integral presentation for the split measure transfers to the matching data by `IntegralData.Matches.byIntegral`. Uniqueness at the imaginary parameter gives the comparison with scalar one for every regular integral realization of those data. Together with smooth existence, `exists_smooth_comparison` produces a smooth integral and a Jacquet comparison, including nonzero entire Jacquet families.

`matchingWhittaker` gives the functional equation for any smooth normalization and any specified entire Jacquet families. `matchingExceptional` first translates the source family using the additional carrying lift in the base chamber, so the equation retains the separate left action. The matching hypothesis can be tested in any inversion coordinates by `SplitWalls.matches_coordinates`. The construction does not establish the split presentation or its trace and analytic inputs for a particular group.
