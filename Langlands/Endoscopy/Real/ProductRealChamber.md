# Increasing compact Cartan weights

`Cartan.Chamber` supplies a position map for `ProductRealCartan` together
with strictly increasing nonnegative weights on the entire coordinate set.
The coordinates correspond to the chosen ordering of the half-sum in that
module. `Discrete.chamber` constructs these data directly from a discrete
presentation of a standard sum.

Let $p$ be the number of orthogonal planes and $l$ the number of lines.
`Cartan.count` adds their contributions row by row to give $N_O=2p+l$.
The distinctness of the standard sum recovers distinct pairs of kind and
weight by `realSum_nodup_iff`. As line weights are zero, the map from
lines to the two signs is injective. Thus `Discrete.lines_le_two` gives
$l\le 2$. Orthogonal weights are positive even integers, so their halves
are positive and pairwise distinct by `Discrete.halves`.

The finite set of these halves has size $p$. Inserting zero exactly when
$l=2$ gives size $\lfloor N_O/2\rfloor$. Enumerating the resulting set in
increasing order and pulling the plane weights back along the enumeration
gives the required injection. When $N_O$ is odd the enumeration is entirely
positive. This includes the empty enumeration for $N_O=1$.

`Cartan.Chamber.product` rewrites the parameter monomial over all
coordinates by extending the exponents by zero off the image of the planes.
The construction chooses an ordering for the standard sum and does not
choose an orientation of an even orthogonal lift.
