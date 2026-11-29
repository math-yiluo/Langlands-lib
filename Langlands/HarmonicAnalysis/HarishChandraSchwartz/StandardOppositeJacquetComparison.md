# The opposite normalized Jacquet action

Let `G` be a connected reductive group over a nonarchimedean local field, with the affine
and finite-type rational-point setting, a maximal split torus and a generic cocharacter.
Fix a standard parabolic from a subset of the simple relative roots and a standard
cocharacter `ζ` for it. The inverse cocharacter has the opposite radical and the same
Levi. `standardOppositeRadicalModulus_eq_inv` applies `rationalOppositeHaarReciprocity`
to the two literal radicals to identify the opposite Haar modulus with the inverse of the
standard radical modulus on the actual standard Levi.

For any smooth complex representation `ρ` of the ambient rational points,
`standardOppositeJacquetEquivDynamic` compares the opposite ordinary coinvariant action
with the normalized Jacquet functor for the inverse cocharacter. The ordinary model is
twisted by the inverse of the original inverse half-modulus, as on the opposite side of the
stable Casselman pairing for the dual representation. The dynamic action is pulled back to
the literal standard Levi along the canonical identification of the two Levi subgroups.
The proof transports the actual equal radical and Levi point subgroups, uses the inverse
modulus identity for the twist, and applies `normalizedJacquetOrdinaryEquiv`.

The comparison supplies the opposite normalization used with the smooth contragredient
in Waldspurger's V.1.1 (1) and (2), printed pp. 289–290. The normalized Jacquet convention
is in I.3, printed p. 243.
