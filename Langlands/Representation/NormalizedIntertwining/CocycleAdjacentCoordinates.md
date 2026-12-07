# Coordinates of an adjacent intertwining integral

The standard integral of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*
(1989), §I.1, integrates over the inverted blocks of the target shape. The
coordinate statements here specialize that domain and its product measure to an
adjacent transposition of source blocks \(i,j\).

`adjacentInversionCoordinates` uses the unique inverted pair to identify the
coordinate index with the entries of a \(B_j \times B_i\) rectangle, where
\(B_j\) and \(B_i\) are the ranks in source order. The order of the ranks in the
rectangle comes from the target shape. `measurePreserving_adjacentRectangle`
reindexes the product of the given field Haar measure and then curries over
the rows. This gives the rectangular measure used in the two-block
Rankin–Selberg integrals.

`adjacentRectangleRadical` inserts the given matrix in the exchanged upper
block. `intertwiningIntegral_adjacentRectangle` transfers the weak integral
along the measure-preserving equivalence. In the new coordinates the
integrand evaluates the section at the inverse signed lift times the
rectangular radical matrix and the evaluation point. The output has the
inverse tensor reindexing from the inversion-coordinate formula.

`adjacentMerge_permutedShape` identifies the merged shape for both block orders.
The lift and inversion radical lie in the Levi of this merged shape. For the
lift, the underlying permutation preserves the merged label of every
coordinate, and multiplication by the diagonal sign leaves that support
unchanged. For the radical, the only possible off-diagonal support is the unique
inverted rectangle, whose two block labels have the same merged label. In
both cases Levi membership follows by forming the diagonal Levi projection
and comparing matrix entries.
