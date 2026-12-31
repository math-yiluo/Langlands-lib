# A fixed Cartan for all orders of the real planes

Let $e$ be a system of oriented real plane coordinates of signs $z$. The chart `reorderChart e p` uses the same planes in order $p$, with signs $z\circ p$. Reindexing the sum for the signed form proves the isometry property. Reindexing the circle variables by the same permutation gives exactly the original rotation, by `reorderChart_rotate`.

For a rotation model, `normOneInclusion` maps the norm-one subgroup `R.zeroGroup` to the full orthogonal group using the given isomorphism with the special orthogonal group. Continuity of the isomorphism and its inverse gives an embedding. Its image is exactly the determinant-one subgroup.

For each assignment of signs with the same positive count as $z$, `exists_ordered_chart` uses `exists_planeOrder` to choose such a reordering and then composes with the chamber order. This changes the coordinates for the Cartan. It makes no assertion that the reordering is an element of the real Weyl group.

Under real linear independence of the frame forms, `exists_normOneInclusion_rotate` lifts every rotation in the reordered chart to the Cartan by `toTorus_surjective`, recording the precise torus coordinates. For a preconnected Cartan and a Cartan positive system, `exists_regular_twistedSquare` applies this to the product of a tuple with its reflection. The mirror identities identify this rotation with the square of the twisted element. The condition `squareSimpleCoordinates` implies ordinary regularity by `denominator_twistedSquare` and `regular_iff_denominator`.
