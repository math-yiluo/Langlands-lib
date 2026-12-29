# Reference inertia on the covering Levi

This is a derived criterion for the relative constant in the comparison of Mœglin–Waldspurger I.6.3 (13), p. 164. It applies to the reference action of an existing `WallPinning`, with its root data and pairing hypotheses.

`Lengths` requires inversion length products on both absolute systems of each pair. Each of the four words on the reference action then equals one by `Projected.reference`, even away from inertia. The reference action preserves the chosen positive signs. This argument does not require the same property of the action on the matching torus.

`RootInertia` uses the Weil image test, an equivariant reading of a geometric point for the conjugator, fundamental weights, simple rank one maps on both sides, generation on the dual side, compatibility of the dual projection on simple coroots and integral scalar periods. On inertia the two root subgroups in each geometric map transform by the field action and the dual root subgroups are fixed. These tests are inputs.

The construction `inertia` transports the degree, geometric Frobenius and inertia inclusion by `IsWeilProjection`. Restriction of scalars and the fixed subgroup theorem place the resulting elements in absolute inertia. The point orbit gives local constancy of the conjugator orbit. Transvection induction evaluates the geometric diagonal, and on the dual side generation extends triviality to the whole group. Compatibility on simple coroots extends to equivariance of the cover. With the four word identities this gives the hypotheses of `LeviInertiaCalibration`. Its computation proves `normalized`, that the relative constant of this pinning is one.
