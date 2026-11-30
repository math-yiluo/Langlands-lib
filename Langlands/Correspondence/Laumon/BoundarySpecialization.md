# Specialization to the generic stalk

The lift of the generic point over the separable closure to the
inertia-invariant neighbourhood induces a map to its base change to the
open curve. This map restricts sections of the direct image on the
neighbourhood to sections of the original sheaf over the separable
closure. A square of neighbourhood maps induces a square of these base
change lifts by the universal property of a pullback.

For a strictly henselian inertia-invariant neighbourhood, taking the
germ at its closed point is an isomorphism onto the direct-image stalk.
The comparison in `FieldMonodromyStalk` identifies sections over the
separable closure with the generic stalk. The two isomorphisms and the
restriction on sections define `boundaryStalkRestriction`, the map used
to identify the stalk with the inertia invariants in Laumon (1987),
(2.2.1), pp. 155–156.

For two conjugate places, the morphism of neighbourhoods commutes with
their closed lifts and with their generic lifts. Naturality of the
closed germ gives the commutative square on the direct-image stalks.
Applying the presheaf to the square of generic lifts after base change
gives the square for restriction on sections. The generic stalk
comparison then identifies the action on sections with field
monodromy. Thus `boundaryStalkRestriction_conjugate` intertwines
`placeStalkTransport` with generic monodromy, for any extension of the
residue isomorphism to the algebraic closures used for the closed
geometric points.
