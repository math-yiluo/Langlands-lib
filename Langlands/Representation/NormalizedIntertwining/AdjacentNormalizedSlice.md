# Lifting a normalized adjacent slice

`RationalFamily.IsAdjacentSliceNormalization` is the denominator-cleared
normalization identity on the active slice for fixed pair factors and an
unnormalized presentation. The construction assumes that the two blocks
are adjacent, that the unnormalized presentation represents the weak integral
for a Borel measure, and that the L-polynomial of the exchanged pair is nonzero.

On compact restrictions, the unnormalized operator agrees with its slice
at the same parameter difference after clearing denominators. Apply the
slice normalization equation to a section transported to the slice. The
normalizing scalars only depend on the difference. Combining the two
cleared equalities cancels the unnormalized slice denominator wherever it
is nonzero. That happens on a neighborhood of a point in the convergence
half-space. The resulting equality is between polynomial chart families,
so it extends to every complex parameter by scalar analytic continuation
and separation by the algebraic dual.

Where the full unnormalized denominator times the normalizing numerator
is nonzero, the equality realizes the slice chart numerator as a scalar
multiple of an actual full intertwining map. A real convergence ray gives
a point where this product is nonzero, and hence a neighborhood with
intertwining lifts. `RationalFamily.adjacentNormalizedSlicePullback`
uses these lifts to transport the slice as a rational family at all full
parameters. Injectivity of compact restriction yields the full
denominator-cleared normalization identity. Its denominator evaluates at
the parameter difference to the denominator of the slice presentation.
