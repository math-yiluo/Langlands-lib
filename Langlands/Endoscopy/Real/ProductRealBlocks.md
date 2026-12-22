# Centralizer signs and the zero weight

Consider an even orthogonal section $\phi$ satisfying `MatchesOrthogonal x φ`
for a discrete real product with standard sum $x$. The construction
`MatchesOrthogonal.blocks` gives an `OrthogonalBlocks` decomposition of
$\phi$ indexed by the original nonsymplectic rows. The line rows keep their
individual indices, even when a torus description would put their sum on
one plane.

The construction follows from the trace comparison in
`ProductRealOrthogonalTrace`. Assemble the rows on the two sides and
project the trace by averaging over multiplication by the complex Weil
element $-1$. The two circle parities and `Presents.project` identify the
result with the trace of the assembled orthogonal rows. The linear
realization given by `IsOrthogonalImage.iff_trace` can therefore be split
into those rows by undoing the enumeration of column indices.
`Blocks.matrix_mulVec` verifies equivariance. `ProductRealIrreducible`
proves irreducibility and inequivalence, and `rowRep_parity` supplies the
symmetric forms.

The general theorem `orthogonalBlockCentralizer` now gives independent
centralizer signs, with the determinant weighted by the block dimensions.
Both the full orthogonal centralizer and the dual centralizer are finite.
The comparison `orthogonalSection` identifies the latter with the special
centralizer and compares the two notions of outer stability.
Consequently $\phi$ is outer-stable precisely when an odd-dimensional
block occurs, which here means a line. Even total orthogonal dimension and
the bound of two distinct lines then force exactly two lines in the stable
case.

For any signed exponent $e$ with this spectrum, `stable_iff_zero` proves
that stability is equivalent to $e_i=0$ for some coordinate. Indeed the
absolute values of $e$ have the same range as the chamber weights. A plane
occupies a position of strictly positive weight. Every unoccupied position
has weight zero. The count of dimensions shows that the plane placement
misses a position exactly when there are lines. Finally `both_iff_zero`
uses `OrientedSpectrum.and_reflected` to test simultaneous factorization by
$e$ and its first-plane reflection. In the absence of a zero, exactly one
of these exponents factors the specified special class, by the alternative
`OrientedSpectrum.or_reflected`.
