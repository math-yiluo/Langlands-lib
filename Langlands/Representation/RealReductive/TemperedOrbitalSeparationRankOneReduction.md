# Tempered orbital separation in split rank at most one

`temperedOrbitalSeparationRankOne_of_smoothCartanExtensions` derives
`TemperedOrbitalSeparationRankOneStatement` from the rank-one Cartan
Fourier coefficient formula and the smooth extension property for
Schwartz functions in split rank at most one.

The proof uses split-rank bound one in
`cartanOrbitalVanishes_of_fourier`, so only ranks one and zero can enter
the induction. `cartanSubgroupRankOneStatement` gives a θ-stable
conjugate of the fixed Cartan at a regular element and the finite
index of the fixed Cartan subgroup in its centralizer. Conjugation
transports the Cartan vanishing back, and the finite-fiber quotient
formula gives the orbital integral for the supplied measure data.
