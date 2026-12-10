# The level at a split place for regular Hecke support

The split unramified chart identifies the local group with the product of general
linear groups at the upper places and the multiplier group. `upperFactorSplit`
separates the chosen general linear factor from the remaining upper factors and
the multiplier. Composing with the adelic splitting gives
`adelicUpperFactorSplit`, whose first projection is local evaluation followed by
the chosen chart coordinate.

The chart's hyperspecial level is a product of spherical subgroups. The same
product description in the adelic coordinates retains the original subgroup
away from the rational prime. `upperPrincipalLocalCondition` imposes a principal
congruence level on the chosen coordinate.

The refinement replaces the chosen hyperspecial subgroup by a principal
congruence subgroup and keeps the projection onto the other factors. At a
product level this amounts to intersecting the original level with the inverse
image of the principal local condition. Transport by inverse-unop gives a
sublevel in the opposite-group convention, so sufficient smallness descends
from the original level.

For an admissible irreducible representation with a nonzero fixed vector at
the original level, the product non-nilpotence theorem applies at the refined
level. The strictly decreasing torus weights yield strictly increasing
valuations of the diagonal entries.

When the principal level is one, a double coset whose chosen coordinate is a
positive power of a strictly ordered torus element is regular at the chosen
place. The proof projects both level factors to the principal congruence
subgroup and applies the separability result for the resulting local double
coset.

The positive tensor span has a finite double-coset expansion for every
positive power. Each representative has a positive torus power in the chosen
coordinate, so these expansions give regular support in the sense of
`HasRegularSupportAt`. The expansion at index zero is empty.

The local inclusion at a different rational prime factors through the kernel of
evaluation at the chosen prime. The support of a globalized spherical function
is contained in the image of the local inclusion on cosets. Every representative
of a coset in this image has first coordinate in the principal congruence
subgroup. Its globalized Hecke element therefore comes from the second factor.
