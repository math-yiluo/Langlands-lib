# The radial Casimir eigen-equation on the fixed Lie algebra

The operator `fixedLieAlgebraRadialCasimirTest` divides a slice test by the positive slice density and then applies its density-weighted quadratic divergence. This is the operator on tests for the density-normalized slice distribution.

On a product inside the exponential chart, the density separates into its orbit and slice factors. Divide each factor of a product test by its respective density before applying the chart identity. The orbit factor then cancels from the operator, and a compact orbit test of integral one gives the fixed Lie algebra evaluation. The smaller product is chosen inside the neighborhood where the chart Casimir identity holds.

`exists_normalizedExponentialSlice_radialCasimir_eigen` gives the normalized slice factor, its evaluation by integration in the orbit variable, and its radial Casimir eigen-equation with the same eigenvalue as the group distribution.
