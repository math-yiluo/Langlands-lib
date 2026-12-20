# Descent of the regular Kostant orbit

`twistedRegularOrbit` proves `TwistedRegularOrbitStatement`. Use the product
of the group frame and the parameter frame on the source of the orbit map,
and the Lie frame on its target. The adjoint action is compatible with the
frames and the twisted section is the image of the split section. These
identities verify the square required by `FramedMap`.

By `regularOrbit`, the split orbit is smooth onto the split regular open.
Surjectivity there identifies its image, and composition with the open
immersion shows smoothness in the full Lie scheme. `FramedMap.smooth`
transfers this to the twisted orbit. A smooth morphism has open image, so
its image equals the interior defining `K.regular`. Its factorization through
that open is smooth by base change and surjective by the image equality.
Finally `FramedMap.range` gives the asserted comparison of inverse image
opens in every frame.
