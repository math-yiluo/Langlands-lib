# Presentations with a specified compact denominator

`UnnormalizedSpecifiedDenominatorStatement` concerns the standard intertwining integral
for a permutation of the blocks of \(GL_{m+1}(F)\), with a compatible system of
quotient measures. Suppose the integral has full domain on an open region of
unramified Levi characters containing a block parameter, and a regular function
\(b\) that is nonzero throughout the region clears the compact operator to a
polynomial operator there. The statement gives a rational presentation whose
denominator is \(b\) pulled back along the block determinants. The presentation
is regular and equals the intertwining integral at the block parameters in the region.

The proof transports the polynomial multiple to the scheme characters and extends
its numerator by `polynomialOperatorExtension`. The identity theorem for polynomial
intertwining equations makes the extension an intertwiner at every character,
including the zeros of \(b\). Compact conjugation transports these intertwiners
to the induced representations. The chart polynomial is obtained by composing
the extended numerator with a fixed source retraction and the target chart map.
On the original region the numerator is \(b\) times the given integral, which
gives the claimed values after division.

This is the specified-denominator form of the construction in
`UnnormalizedRegionContinuation`, using the polynomial extension and the
intertwining identity from `RationalUnramifiedOperatorContinuation` and
`RationalUnramifiedIntertwiningContinuation`.
