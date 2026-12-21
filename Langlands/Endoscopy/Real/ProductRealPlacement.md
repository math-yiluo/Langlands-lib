# Regularity and realization for all signed plane placements

In `ProductRealChamber`, the half-weights of the orthogonal planes occupy
increasing positions with a possible zero in type D. The signed permutations
`Cartan.Move` used for the torus monomials in `ProductRealOrbit` also describe
the actual linear functionals obtained by placing these planes on a compact
Cartan in a different order.

`Chamber.position` composes the embedding of planes with the permutation.
`Chamber.signs` reads off the signs before the permutation. To realize any
pair of positions and signs, `Chamber.exists_move` extends the bijection
between the two embedded copies of the plane set to a coordinate permutation
and extends the signs by false. The permutation is purely combinatorial.
No assertion of conjugacy under the real group is required.

`Frame.parameter_move` writes the functional as a sum of coordinate forms
with coefficients `Chamber.exponent`. Reindex by the permutation and discard
the unused coordinate, if present, which has weight zero. Using
`Frame.StandardCoroots`, `Frame.moved_coroot` gives a sum or difference of
two distinct coordinates, or a single coordinate for a long root in type C.
The absolute values are the distinct chamber weights in permuted order.
In type C they are all positive. Thus every coroot evaluation is nonzero,
including in type D when a single weight vanishes. `Frame.regular_position`
passes from these positive roots to all roots.

For a group satisfying `IsConnectedRealPoints`, `Frame.realize_position`
uses this regularity and `Cartan.noNegative` to construct an elliptic seed.
`EllipticSeed.realize` supplies a discrete series modulo the split component
with trivial split character and a nonzero coefficient at the resulting
genuine lift. This construction does not classify the equivalences between
the resulting representations.
