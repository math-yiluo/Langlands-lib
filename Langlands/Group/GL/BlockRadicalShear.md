# Multiplication in complementary block coordinates

Let \(B\) be a block shape over a commutative ring \(R\). A strictly upper
pair \(i<j\) indexes the space of \(B_i\times B_j\) matrices. For a decidable
predicate \(P\) on these pairs, `RadicalPatternCoordinates` is the product
of the block spaces over the pairs satisfying \(P\). The map `radicalPattern`
sets the remaining blocks to zero and reconstructs the element of the
unipotent radical. It is continuous when \(R\) is a topological ring.

Suppose \(R\) is second countable and the ring and radical have their Borel
measurable structures. Give each block a sigma-finite, additive
left-invariant measure. The theorem `measurePreserving_radicalPattern_mul`
says that multiplication pushes the product of the measures on the \(P\)
and \(\neg P\) coordinates to the full product measure transported to the
radical by `radicalCoordinates.symm`. The theorem takes the product
coordinates in the order \(P,\neg P\) and allows either multiplication
order. The factor supported on \(P\) comes second when `reverse` is true.

## Proof

The measurable equivalence `MeasurableEquiv.piEquivPiSubtypeProd`
identifies the two complementary products with the full product, with
its measure given by `measurePreserving_piEquivPiSubtypeProd`.
Write \(A\) and \(D\) for the two zero-filled coordinate families
obtained from a full coordinate family \(X\). The coordinate formula
`radicalCoordinates_symm_mul_symm` gives the \((i,j)\) entry after
multiplication as

\[
X_{ij}+\sum_{i<k<j} A_{ik}D_{kj}.
\]

In the reverse order the sum is \(\sum_{i<k<j} D_{ik}A_{kj}\).
The gaps \(k-i\) and \(j-k\) are strictly smaller than \(j-i\).
In either case the correction depends only on coordinates of smaller
gap. It is continuous by continuity of masking, the radical coordinate
maps, subtraction and multiplication. The proof applies
`HarmonicAnalysis.finiteTriangularTranslation` with the gap \(j-i\) as
the rank, then transports the resulting measure to the radical.

## Provenance

This block-coordinate result follows from the radical multiplication
formula in `Langlands.Group.GL.BlockUnipotentCoordinates` and the
finite triangular translation theorem. It applies to the split of
upper block pairs into those inverted by a block permutation and
those whose order it preserves.
