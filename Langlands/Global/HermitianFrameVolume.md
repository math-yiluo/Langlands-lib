# Finite frame covolume from stabilizer volumes

For a rational division algebra with involution of the second kind, an
invertible symmetric coefficient and a normalized frame family,
`IsNormalizedFrameFamily.finite_domain_mass` proves finite ambient covolume
from finite rational covolume in every frame stabilizer. Consequently
`distinguished_masses_of_stabilizers` identifies the two masses prescribed by
orbit rectangles at zero and the coefficient with the real mass of the
ambient fundamental domain.

## A common compact set

The additive frame Haar measure is infinite on the whole space, so
regularity gives a compact set of mass greater than one. Every frame
isometry preserves that measure. Blichfeldt's theorem applied to the
preimage of the compact set and the additive lattice of covolume one gives
two intersecting translates by distinct lattice points. Their difference is
a nonzero lattice point whose image lies in the compact difference set.
Thus `exists_compact_frame_hits` gives a single compact set $C$ that works
for every isometry.

## Bounding the domain

Cover the ambient fundamental domain by the sets on which a specified
nonzero rational vector maps into $C$. Countable subadditivity bounds its
mass by the sum over these vectors. Grouping the terms by rational level
and translating by the rational transporters gives the sum of the orbit
measures of $C$. This step uses disjointness of the transported domains
within each level and applies even when the original domain has infinite
measure.

The two distinguished stabilizers give right invariance of ambient Haar
measure by `frame_rightInvariant`. The finite stabilizer volumes then give
orbit rectangles and express each orbit measure as a finite nonnegative
multiple of the normalized fiber. Each fiber is finite on compact sets and
concentrated on the corresponding real and finite levels. Hence only the
levels in `frameCompactLevels` can contribute. These are finite in number
by compactness of the two images and discreteness of the rational diagonal.
This proves the bound needed for `distinguished_masses_division`.
