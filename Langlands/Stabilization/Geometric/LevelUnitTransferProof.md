# Matching the two proper sums at the unit

`levelUnitTransfer` proves `LevelUnitTransferStatement` by the argument of
Corollary 8.2 of James Arthur, *A stable trace formula I. General expansions*,
§8, pp. 107–108, restricted to stable basis elements.

For each group row, apply the \(M=G\) transfer statement using its singleton
extensions, coefficient one and local model. For a datum at \(V\) the
unramified branch identifies the two bounded orbital integrals. When
the auxiliary index is a product, use `productE_apply` to separate the
bounded factor from the value at \(V\). The latter agrees with the value
at the image by matching at \(V\). If the image there is empty, both the
first factor and the value at the enlarged image are zero. Otherwise
the image of the product is the product of the images, so a second
application of `productE_apply` gives the equality. The other indices
are covered by the two support conditions.

For each additional datum on \(S\), an empty image contributes zero.
At a product image, its bounded orbital integral agrees with the source
row of a ramified target and therefore vanishes by the zero branch of
the group transfer statement. The product evaluation is then zero.
At a nonproduct image the asserted vanishing is the support hypothesis.
