# From adelic levels to standard charts

`WeilLevels.levels` compares the given level over $F$ with integral matrices
over $K$ at almost all finite places. The product of the given compact opens,
with the identity at infinity, is compact by `AdelicLevels.compact_finiteProduct`.
The inverse image of the finite integral matrix subgroup is open. On a compact
set, imposing triviality at sufficiently many places forces membership in any
open neighborhood of the identity, by `eventually_away_mem`. Applying this to
single-place insertions puts the projection of the given level inside the
integral matrices simultaneously at all places above almost every $p$.

Conversely, take the image of the compact finite integral matrix subgroup in
adelic group points over $K$. Transport the open condition of membership at
all finite levels over $F$ back to this group and apply the same compactness
argument. Removing the restrictions of the finitely many exceptional places
ensures that every integral matrix inserted at any $w\mid p$ maps back into
the level at $p$. The single-place identity in `weilLocalFactors` then gives
the membership equivalence. Removing the projected integral matrix from a
level element gives the commuting complement by the same theorem.

`criticalWeil` identifies local integrality with the spherical subgroup and
uses `adelicHomeomorph_ofPlace` to compute the determinant twist on an
inserted matrix. The standard diagonal with $i$ uniformizer entries gives the
$i$th power of the local character value, by
`finiteLocalDeterminant_standardDiagonal`. Together with `WeilSatake` these
facts give `StandardFactors`. Finally `canonicalWeilIsometry` supplies the
intertwiner required in `criticalCoordinates`, so Satake surjectivity gives
`StandardCharts`.
