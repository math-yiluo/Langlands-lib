# A single finite set of ordinary places for every twist

`OrdinaryPlace.Support` consists of an exceptional set $Z$ for a family
of cyclic ordinary orbit lists and a bound outside $Z$ placing the
common norm kernel inside the ambient model level. In particular $Z$
serves all twists and degree cuts for the family. The set may be enlarged.

## Construction

For `ofUnits` assume common prime characteristic prime to each Weyl group
order, normalized Lie families, invariant frames and Levi root sets.
Assume that the parameters are integral, all root values are units and
the chosen ambient vectors belong to the model lattices almost everywhere.

The count at a unit place gives one local cell. Integrality of the base
vector makes the identity pass the local test, since lattice membership
persists after completed scalar extension and each branch of the identity
has that same vector. The root conditions in the Levi give the unit base
locus almost everywhere and hence the compact bound by `cofinite_level`.
`ofCofinite` combines the exceptional sets of these three conclusions.

## Application to the mass

`Support.finite` embeds the set of matching tuples into the finite product
of local cell sets over $Z$, via the exceptional set equivalence. With
standard measures, the stabilizer is contained in the cyclic compact level
and has finite index there. Outside $Z$ the chosen representative is
integral. The compact bound places the whole cyclic compact level in the
fixed integral subgroup, which stabilizes that representative. This proves
`Support.levels` without any dependence of $Z$ on the twist.

`Support.mass` assumes the given centralizer Frobenius agrees with the
cyclic one, the principal Frobenius is bijective, and the twist has degree
zero. Assume the kernel on coinvariants and the matching tuple and degree
pairs are finite. In the rational presentation take the compact subgroup
$U$ in degree zero, with finite class index and finite principal units.
Then the labelled hits and the twisted fixed groupoid are finite, and the
groupoid mass equals the rational quotient factor times the number of
hits labelled at $Z$. Indeed equality of the two Frobenius maps identifies
their fixed subgroups by the boundary equation. Apply `rational_mass`
using the preceding level bounds, the ordinary label equivalences and
the diagonal image of $U$.
