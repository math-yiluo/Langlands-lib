# Recovering the signed weights from a Weil representation

`weilCircleTrace` evaluates the matrix trace of an archimedean Weil representation
on the unit circle in the complex subgroup of the real Weil group. This is a
construction from the real rows and the reciprocal pairs in `ProductRealCircle`.
Conjugating the matrices preserves this function. Twisting by `RealLine.sign ε`
also preserves it because that character restricts trivially to the circle.

For the orthogonal side of a `Discrete` sum, `Blocks.Assembled.weilCircleTrace_eq`
computes the trace in any `Chamber`. On a plane of even angular exponent $l$,
the diagonal entries are $z^l$ and $z^{-l}$, the pair of circle characters for
weight $l/2$. A line contributes one. The proof subtracts the dimension before
summing, so each line and each unused coordinate of weight zero contributes zero.
It can then reindex both sums by the planes. The trace of the block diagonal
matrix is the sum of the traces, also after reindexing the basis. Restoring the
dimension gives the chamber formula, including the constant term in odd dimension.

`Blocks.Assembled.circleTrace_iff` applies the character independence calculation
of `ProductRealCircle`. A list of integer weights gives this trace exactly when
it satisfies `SignedSpectrum`. This test allows both sign parities in type D.
It does not decide membership in a particular real Weyl orbit.
