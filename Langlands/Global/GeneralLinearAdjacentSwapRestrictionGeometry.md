# Matrix geometry of the adjacent-swap restriction

Let \(B\) be a block shape and let \(j,j+1\) be adjacent block positions.
Permuting those positions and merging them gives a single block of size
\(B_j+B_{j+1}\). The source shape on this merged block has the two sizes
in the original order. This is the source shape of the adjacent-swap integral
in `GeneralLinearAdjacentSwapStagesTwist`.

The map `adjacentSwapLeviPair` inserts the two source Levi entries at positions
\(j\) and \(j+1\), with the identity in all other positions.
The map `adjacentSwapMatrixEmbedding` reindexes a matrix of rank \(r+t+2\)
to the merged block and acts as the identity on the other blocks. Here the
two original blocks have sizes \(r+1\) and \(t+1\).

The parabolic and diagonal projection identities for the single-block embedding
show that the image of the source unipotent radical has trivial ambient Levi
projection. For source Levi points those identities determine the
ambient diagonal blocks. Entries between the two adjacent source blocks vanish
by the source block-diagonal formula. Entries outside the merged block come
from the identity matrix. This proves that insertion of the two-block Levi
point is the ambient Levi embedding of `adjacentSwapLeviPair`.

The rank-transport lemmas identify the embedded source unipotent subgroup in
rank \(r+t+2\). Transport through the adelic matrix equivalence then shows
that `adjacentSwapRestriction` evaluates the ambient function at the image of
`adjacentSwapMatrixEmbedding`, followed by the fixed right translation.
