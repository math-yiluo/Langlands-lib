# Stable conjugacy and the height domain across components

For the stable products of Arthur, *A stable trace formula III*,
§3, pp. 39–41, one needs to know which tuples of local ordinary
orbits occur in a regular stable sum on the central height domain.
`RegularOrbit.boxEquiv` identifies the ordinary orbits of such a sum
with the entire product of their sets of distinct local projections.
The finite set of places must contain the archimedean places. The
number of components is unrestricted.

`Localization.characterAt` base changes a rational character and
transports it to the specified local component. `eval_match` uses
compatible global and local frames from the localization. On the
geometric point, the local frame intertwines the two characters by
`CharacterMatch` and the base change identity for character values.
Conjugation does not affect character values. Faithful flatness of
the field extension then gives equality on the original local points.

`GlobalKGroup.height_character` calculates the corresponding entry of
the local height as the logarithm of the place norm of that character
value. Summing gives `height_match` for tuples that are geometrically
conjugate at every place.

In `domain_across`, first multiply the second tuple by the central
translations occurring in stable relatedness. This preserves membership
in the height domain. Membership means that the height is the image
of a functional on the characters of the common central torus. The
same functional works for the first tuple, since every character has
a match on the other component and the two restrictions to the
central torus agree.

Finally choose a representative at each place of any tuple of local
projections of a single stable class. The resulting point is stably
related to a point in the original sum, so it satisfies the height
condition. `admissible` and the ordinary orbit assembly criterion
give surjectivity. Injectivity follows from determination of an
ordinary orbit by its projections. Mixing projections from different
stable classes may still require a height condition.
