# The quotient of a multipliable root block

`exists_moyPrasadRootHom_on_products` constructs the comparison from the
intrinsic point-to-tangent coordinates of weights $a$ and $2a$. For each of
the two depths, the unitary block model has integral-point image equal to
the product of the ordinary and doubled-root filtrations. Its Lie lattice
maps to the block part of the ambient Lie lattice, and
`exists_blockVectorLie_of_models` describes that image as the sum of the
two coordinate images.

The doubled root centralizes the ordinary root group. Its intersection
with the ordinary filtration at depth $r$ lies at depth $2r$ in the
doubled-root filtration and therefore at depth $s$. The two tangent weights
have zero intersection. These facts give the hypotheses of
`hasMoyPrasadQuotientIsoOnProducts_of_centralProduct`, which supplies
surjectivity, the depth-$s$ kernel, and the value on every two-factor
representative. This uses the ordinary and central filtrations of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.4.
