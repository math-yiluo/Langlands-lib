# Covered Levi character detection from local integrability

`KPCoveredLeviStarDetectionReductionStatement` states the implication
from `KPCharacterLocalIntegrabilityStatement` to
`KPCoveredLeviStarDetectionStatement`. Both propositions retain their full
quantifiers.

The hypothesis gives a locally integrable representative of each irreducible
admissible character on each positive-rank Kazhdan–Patterson cover, its local
values over the regular semisimple set and a local bound after multiplication
by the square root of the absolute Weyl discriminant. The conclusion concerns
nonzero genuine smooth modules of finite length on covered standard Levis for
the specified family of covers. Each such module has a nonzero local character
value at some `kpLeviStar` for which every block power is regular semisimple.

The implication isolates the use of the character theorem in the detection
argument described in `KPCoveredLeviStarDetectionStatement`. The blockwise
power ranges contain identity neighborhoods, and the regular locus has full
measure. On the individual covers, integrating character densities on small
compact open subgroups thus relates values at regular powers to dimensions of
fixed spaces. Passing through the subgroup with power determinants allows this
argument to apply to the covered Levi without assuming a character theorem on
the Levi itself.
