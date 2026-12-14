# The finite contravariant realization by primitive Witt covectors

`realization` constructs the finite Dieudonné realization from affine point reconstruction over a perfect field. It takes the module of primitive covectors of the chosen Hopf algebra and acts by pullback. Reconstruction gives full faithfulness and the point scheme construction gives essential surjectivity. The exactness criterion uses the resulting Cartier pairing. The Fitting computation gives the rank clause, and the Frobenius criterion detects étaleness.

The same realization has four comparisons.

* The Cartier duality comparison uses the primitive pairing and reversal of exact sequences by finite Cartier duality.
* The first coefficient modulo the square of the augmentation ideal gives the natural cotangent isomorphism. The geometric comparison follows by specializing `affineIdentityCotangent` to finite groups.
* `primitiveBaseChangeEquiv` supplies base change along any extension of perfect fields, with the two operator identities and naturality.
* Specializing this very equivalence to the Frobenius algebra structure gives the linearization in the relative Frobenius comparison. As in `PrimitiveBaseChangeCoordinates`, naturality of the Hopf spectrum identifies pullback of a coordinate with pullback of its global section. Each coefficient of a base changed primitive is pulled back along the first projection. Pulling it back further along the relative Frobenius in `commGroupRelativeFrobenius` raises the original coefficient to its characteristic power, which is exactly covector Frobenius.
