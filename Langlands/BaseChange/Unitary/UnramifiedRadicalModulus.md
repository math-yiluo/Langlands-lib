# Compact containment in the radical

These facts supply part of the Haar normalization for the intertwining
integrals in Casselman (1980), *The unramified principal series of p-adic
groups I. The spherical function*, §3, pp. 397–399. They follow from the
dynamic description of the Borel in `RationalBorelOppositeDynamics`.

Every closed subgroup of the positive radical is unimodular. Indeed, transport
a compact set to the contracting subgroup for a cocharacter presenting the
Borel. `dynamicUnipotent_isLimitOfCompactSubgroups` puts the transported set
inside a compact subgroup. Map that subgroup back and intersect with the
closed subgroup. This proves compact containment there, which implies
unimodularity by `isUnimodularModulus_of_isLimitOfCompactSubgroups`.

The given torus also lies in the opposite parabolic since its inclusion factors
through the opposite Borel. Conjugation by the opposite parabolic preserves
its dynamic contracting subgroup. Transporting this inclusion and applying it
to the torus element and its inverse gives normalization of the opposite radical.
