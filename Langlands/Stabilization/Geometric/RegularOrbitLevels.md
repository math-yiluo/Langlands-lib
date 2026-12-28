# Component patterns in regular stable orbital sums

For the place products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, a tuple of ordinary orbits in a regular stable class must
admit a lift in the global central height domain. This module reduces
the condition of `RegularOrbitFactors` to the component indices of the
tuple. It assumes that the set of places contains every infinite place.

`GlobalKGroup.localHeight_conj` compares the **global** height contribution
of two geometrically conjugate local points in the same localized
component. Base change of a rational character and restriction along the
inverse localization isomorphism give a local rational character. Its
values agree by `MultipleGroup.GeometricallyConjugate.character`.
Naturality of character evaluation under extension of coefficients
identifies the units used to evaluate the character on the local points.
Taking the place norm and its logarithm proves equality of heights at any
place, including an infinite one.

In `RegularOrbit.stable_level` a local central translation contributes
zero to the quotient height by `quotientHeight_factorImage`. Thus for
stably related tuples in the same component the sums of the local
quotient heights agree. Membership in the central height domain passes
from either tuple to the other.

`compatible_iff` proves that a combination of projected ordinary orbits
is admissible exactly when it can be represented with the component
indices of some member of the stable class. Indeed, each local coordinate
is related to that member by the defining local stable relation. The
reverse implication follows from the reconstruction of ordinary classes.

All combinations are admissible if the global component index is a
subsingleton. This follows from surjectivity of localization on indices.
All combinations are also admissible for a field with exactly one
infinite place. Choose the member with the desired projection there.
At every finite place the local component index is a subsingleton.
No conclusion about other patterns of infinite components is required.
