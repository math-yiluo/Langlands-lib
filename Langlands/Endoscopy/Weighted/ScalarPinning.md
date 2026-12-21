# The chosen pinning over a square of fields

Consider field towers $F\subset E\subset L$ and $F\subset K\subset L$ with
common composite and $L/E$ algebraic. Let $P$ be Galois pinning data over $F$
with splitting field $E$. We need Galois pinning data over $K$ with splitting
field $L$ that keep the original choices of root vectors. Here Galois pinning
data mean the structure `GaloisPinningData`. Equivariance of the vectors under
a Galois action is a separate condition.

`ScalarPinning.extend` first extends the split pinning over $E$ to $L$ by
`SplitPinning.baseChange`. It then uses the canonical comparisons

$$
 (G_E)_L\simeq G_L\simeq (G_K)_L,\qquad
 (T_E)_L\simeq T_L\simeq (T_K)_L.
$$

These comparisons commute with the torus inclusions by naturality of the two
tower isomorphisms (`square`). The auxiliary construction `transport` takes a
split pinning and a commuting square of this form. It transports the root
datum and base by the torus isomorphism. For each simple root, it composes
the original trivialization with the map of Lie weight spaces given by the
group isomorphism. Evaluating at one proves `transport_vector`. Together with
the scalar extension formula for split pinnings, this gives `vector` for the
full square. Under the simple root bijection `simple`, the index is unchanged
and the new vector is the image of $1\otimes X$ under scalar extension of the
Lie algebra followed by the differential of the group comparison.

The equivalence `datum` of root data is the composite of the two lattice
equivalences. It induces an equivalence of Weyl groups, so their common order
remains a unit in $L$ if it is a unit in $E$ (`weyl`). `mapCoordinates` uses
root compatibility and transposition for a root datum equivalence to transfer
the labels and coroot functionals in `LeviCoordinates`. Applying it to `datum`
gives `coordinates`. On a weight this is base change from $E$ to $L$ followed
by precomposition with the inverse of the torus comparison (`weight`).
