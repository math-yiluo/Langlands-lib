# Comparing reference words over a common Galois group

In the comparison motivated by Mœglin–Waldspurger I.6.3 (13), p. 164, the acting groups for two reference pairs may be distinct presentations of the Weil group. `WordPair.OverGalois` specifies a homomorphism over the common Galois group, compatibility of actions on the coefficients, and an adjoint transport of words after reindexing.

`LocalLogs.along` pulls back the local extension tests using the identity on the Galois group. In `LocalLogs.reindex`, the extensions of the two factor sets agree on the dense image of the second group squared. They are locally constant and therefore equal. This identifies their continuous classes. `ExtendsAlong.restriction` then identifies the second class with the one computed after restricting the complexes.

For a move of word pairs, `Move.translations` converts the two equations of `WordFrame.Transport.boundary` into the boundary equations for `LocalLogs.transport`. The geometric translation must be inverted because the equation for the geometric frame expresses the target as a translate of the image. The dual equation already has the required orientation. The result `OverGalois.continuous_eq` follows by reindexing and applying this transport. It uses the extension tests for both reference pairs and does not require comparing homomorphisms on ordinary Weil group cohomology.
