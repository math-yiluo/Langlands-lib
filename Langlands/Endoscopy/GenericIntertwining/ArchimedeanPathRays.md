# Grouping a signed path by wall directions

A two-step `LiftScalar.Path` uses signed indices in the coordinates of the
initial chamber. In applications the indices can be dual weights or reduced
roots. A single direction in a real root arrangement can account for several
indices. This module derives the product formulas for such a grouping from
`LiftScalar.Path` and `RootArrangement.Labeling`.

`Path.support` consists of the first positive set and its negative.
`Path.Rays P C i j k` assigns a direction to each index. On the support,
the assignment respects negation and detects the three positive sets.
Specifically, the tests on the index $β$, its image $w_1 β$, and its image
$w_2(w_1 β)$ use the same direction in chambers $i,j,k$ respectively.
The direction map is data. Its existence for a particular root system
requires a separate argument.

`Rays.fibre` selects the indices of the support with a specified direction,
and `Rays.group f` multiplies their factors in a commutative monoid.
For the first, second, and direct steps, `prod_first`, `prod_second`, and
`prod_direct` identify the product of the groups over crossed directions
with the product over the corresponding indices of the path.
`prod_returning` gives the same formula for the signs $+,-,+$.
Indeed, the path maps preserve signed support, and disjointness of each
positive set from its negative turns a negative test into failure of the
positive test. The indices of interest are therefore precisely the inverse
image of the indicated directions inside the support. The formulas follow
by `Finset.prod_fiberwise_of_maps_to` and include empty fibres.

Negation bijects the fibres of opposite directions. Consequently `group_neg`
identifies the group at $-α$ with the group of $β \mapsto f(-β)$ at $α$.
Multiplying the two groups and applying `prod_returning` gives `prod_pairs`,
whose right side contains $f(β)f(-β)$ once per returning index.
