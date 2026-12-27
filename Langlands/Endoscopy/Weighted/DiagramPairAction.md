# The twist and reflection on adjacent coordinates

The reflection calculation developed here for the normalization comparison
motivated by Mœglin–Waldspurger I.6.3 (13) uses the two columns of simple
roots on a multipliable wall. Start with `WallPairs` and its coordinates
from `DiagramAdjacentTori`.

`Twist` describes a permutation of these coordinates by its effect on
all tuples restricted from the absolute index set. If the original
diagram twist preserves the absolute simple roots, any permutation
preserving restrictions and root sums gives such a twist. `twist` uses
`WallPairs.permutes` to pick an exchange flag for each pair. It pulls
back by the permutation of highest lifts and exchanges the two entries
where indicated. Its inverse reads the flag at the inverse image.
`Twist.constant` applies the tuple identity to a constant family.

For a cover of an absolute torus use this twist for the pullback on
characters. The two instances of `Cover.diff` give the paired differential.
Assuming the lattice action exchanges partner coroots with negation,
`reflect_member` takes the product of their individual evaluations and
`InDatum.action` constructs the action required for the pinning adjustment.
With the full cocharacter sum formula for the wall reflection,
`reflect_value` also calculates the first root coordinate of a reflected
point. The correction uses the product of the two coordinates, so dividing
leaves the inverse of the second coordinate.

Finally `Twist.fixed` restricts the fixed coefficient equations of
`AbsolutePinningParameter` to the two columns. This gives the tuple
identity for the positive pinning adjustment without requiring the
order within pairs to be invariant.
