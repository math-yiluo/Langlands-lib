# Composition of the apartment comparisons in a tower

The apartment clause of tame building descent includes a factorization of the
source torus, an affine chart map and a formula for its derivative. Given the
apartment clause for each of two successive maps, compose the two affine maps
and the affine comparison between the iterated and direct upper base changes.

`GaloisPointComparison.towerTorusMap` composes the base change of the first torus
map with the second torus map, using the inverse of the pullback comparison on
the source torus. Naturality of inner automorphisms, base change and rational
points gives the torus factorization for the translated composite chart.
Naturality of the cocharacter pullback and the tower identity for cocharacter
base change identify the corresponding composite on real cocharacters.

`KPBuildingAssignment.HasTameApartmentComparison.tower` composes the affine
linear part formulas modulo the root annihilators. The scalar is the product of
the two scale factors, as in the inertia tower in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Theorem 12.9.2, printed pp. 463–464.
