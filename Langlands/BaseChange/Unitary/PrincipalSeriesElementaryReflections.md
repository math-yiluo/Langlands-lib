# Inversions of elementary reflections

This module relates the reflections of `PrincipalSeriesEntryReflections`
to the concrete permutations of the split, inert and middle rank-one
blocks. The equality is componentwise, by evaluating transpositions on a
pair consisting of a component and a position. Each elementary reflection
exchanges the endpoints of its entry and is an involution. In the inert
case the two transpositions are disjoint, hence commute.

`Reverses` compares the two permuted endpoints of a matrix entry.
`IsElementaryEntry.reversed_pairs` gives two consequences when the
reflection at an elementary entry $e$ reverses an upper triangular pair
$f$.

* If neither endpoint of $f$ is fixed, then $f$ equals $e$ or its mirror.
* Every mirror-compatible permutation family reversing $e$ also reverses
  $f$, even if an endpoint of $f$ is fixed.

Indeed, the adjacent swaps can reverse only their defining pairs.
Swapping the positions on either side of the center in odd dimension
also reverses both pairs through the central position. Every compatible
permutation fixes that position and sends the other two positions to a
conjugate pair. If it reverses their order, their images lie on opposite
sides of the center in that reversed order. This proves the second claim
for the two additional pairs.

For arbitrary matrix root data, `MatrixChart.inversions_elementary` now
gives a singleton inversion set by the order criterion of
`PrincipalSeriesMatrixInversions`. If the inverse of $sx$ reverses $e$
and $s$ is the reflection at $e$, then $x^{-1}=(sx)^{-1}s$ preserves the
order on $e$. Under block preservation, `MatrixChart.mapsRoot_elementary`
therefore provides a positive preimage under $x$ of the same rank-one kind.
