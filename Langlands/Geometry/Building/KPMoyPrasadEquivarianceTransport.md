# Transport of Moy–Prasad depth groups, lattices, and comparison squares

`map_minimalCongruentMoyPrasad_of_mapsPoint` uses the split-torus isomorphism
and conjugating element in the point transport relation. The matched-torus
comparison transports the depth group under the composite isomorphism.
Conjugation by the inverse element identifies that group's image with the
depth group at the target point and cancels the inner factor in the composite.
This uses the subgroup transport and building action of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Propositions 7.3.17 and 7.6.4.

`map_moyPrasadDepthLie_of_mapsPoint` applies the smooth homomorphism
extension property over the maximal unramified integers to the isomorphism
and its inverse, using the two depth models of Theorem 8.5.2. The differentials
of these extensions give the two lattice inclusions. Their composition on
the generic Lie algebra is the identity.

`moyPrasadModel_homs_of_unramified` applies the base-field extension property
of Corollary 2.10.10 and Remark 2.10.19 to the depth-group transports in the
chosen lift. The two extensions are inverse by generic rigidity. The model
isomorphism identifies the integral points and the Lie lattices over the
base field.

`moyPrasadEquivariantAt_of_unramified` descends a representative square.
Rational scalar extension and Lie scalar extension commute with the
automorphism on representatives. The square upstairs identifies the images
of the two resulting depth-`r` tangent representatives modulo the lifted
depth-`s` lattice. The latter is the lattice of the base-changed depth
model by `moyPrasadDepthLie_eq_baseChangeUnramified`, which compares two
smooth models with the same integral points. Descent of membership for
the difference of the representatives gives equality in the quotient over
the base field.
