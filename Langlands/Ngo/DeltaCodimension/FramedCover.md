# Comparing the twisted cameral cover with the local algebra

In the local calculation for Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Proposition 5.7.2, one uses the split cameral algebra after choosing a
line frame and an outer torsor frame. The following comparison explains how
the resulting cover and the Weyl action relate to the twisted ones.

The functions `spacePoint` and `basePoint` restrict both frames along a map
of test schemes and project the coordinates to the split toral space and
base. Each function is injective because the other component of the map to
the fibre product is fixed. These functions commute with pullback and
intertwine the cover maps. Given a point of the split toral space above the
specified base point, its structural map is forced, so one can pair it with
the structural map of the test scheme and invert the coordinate equivalence.

`framed_square` applies this construction to the lift from `split_square`.
To verify the universal property it suffices to work over the curve. For a
cone, take the unique factorization of its coordinates through the split
square. Its projection to the disc makes it a map over the curve, and
injectivity of the coordinate functions gives the required equations.
Forgetting the map to the curve preserves the pullback. The chart formula
for the Weyl action gives `spacePoint_act`. The inverse Weyl element acts on
functions over the power series ring, so its spectrum fixes the map to the
disc. Naturality of the coordinates and `split_equivariant` then give the
action equation with the prescribed deck sections. The map from the disc
to the twisted base is over the curve, so its composite to the curve is the
given structural map. This identifies the result with `IsCameralDisc`.

Finally `discriminant_ne_zero` pulls the regular open back in the base
coordinates. Since scalar extension preserves the root discriminant, a zero
value on the arc would make this principal open empty.
