# Finite right periods and local tests on central cosets

The extension in `LiftHeight` has a uniform compact open right period on
each finite axis. The proof adapts `Geometric.HeckePeriods.isOpen_periods`
to translations along a single axis of a product with infinite places.

For `local_level`, start with any compact open subgroup at the finite place,
which exists by van Dantzig's theorem. Its image on the axis lies in the
height domain by `Split.compact_le`. Translation by it leaves the cutoff
unchanged. After retraction such translation also leaves every
archimedean entry unchanged. Near each pair $(x,1)$, the retracted point
and its translate lie in the same local expression for the smooth test.
Consequently the values agree in a neighborhood of the pair.

`open_axis` applies the tube lemma on a compact set of representatives for
the nonzero values. Central equivariance extends the resulting equality to
all nonzero values. Intersecting the neighborhood of the identity with its
inverse gives the equality at zeros as well. The period subgroup is thus
open. Choose a compact open subgroup inside it at each finite place. By
`HeckePeriods.axis_product` these periods can act simultaneously.

For a point $x$ with nonzero value, vary a single finite coordinate $v$ to
obtain a slice. `Central.axis` computes its character by inserting one
central element into the product. `normalized_cell` divides the slice by its
value at $x_v$ and sets it to zero off the central saturation of $x_v H_v$,
where $H_v$ is the chosen period subgroup. This preserves equivariance and
right invariance. The result is locally constant, has compact representatives
$x_v H_v$, and equals one on that coset. `Level.local_test` extends it by
zero on the other local components to give the test of
`Endoscopy.Global.LocalTests`. The normalization uses the nonzero slice,
so the original transfer level needs no character triviality assumption.
