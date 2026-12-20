# Matched integral bases throughout a paired interval

This module derives the integral basis data used in the lattice comparison
for C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 17.1 and Lemma 17.18, pp. 180–181 for the
latter. The comparison applies to nested Levi pairs, including those whose
simple coroot systems need to be chosen separately for each inclusion.

`PairedChamber.of_directions` constructs both chambers from invariant
Levi directions at the bottom of the first interval. It refines the cut
there and transports the result across the rational isogeny.
`PairedChamber.matching` then applies `SimpleRays.matching` in the second
rational cocharacter space. The common line set is supplied by the
larger Levi pair. The common face form identifies which simple vectors
belong to the smaller pair, since each scale is positive.

To form `PairedChamber.bases`, enumerate the first simple system and use
the matching to enumerate the second. Apply a group element to the
scaled vector equality. Equivariance of the isogeny gives two expressions
of the same vector as a nonzero multiple of a member of the second basis.
Independence forces both the indices and the scales to agree. This gives
a single permutation action, stable subset and orbitwise constant scale.
The integral span assertions come from the two chamber bases.

`PairedInterval.ofDirections` constructs a `PairedInterval` from a family
of Levi pairs monotone on both sides with specified bottom and full top,
given first-side directions at the bottom. `PairedInterval.adapted` also
proves `Cuts.Adapted` for both sides under the same direction hypothesis.
It restricts a pair of ambient chambers to the reflection subsystems
appearing in the two stable recursions.
