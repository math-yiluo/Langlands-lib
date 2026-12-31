# Signed orbit witnesses from a fixed Levi subgroup

`DiagramOriginalPinning.OrbitCoordinates.FixedLevi` records a geometric embedding of a pinned group into the ambient group, fixed by the translated automorphism. Its torus map must commute with the inclusions and induce the diagram map `C.g` in the specified cocharacter coordinates. The definition uses only these properties of a Levi. In particular it does not require an isomorphism onto the connected fixed group.

`FixedLevi.weight` takes a nonzero vector in a Levi root space. The differential of the embedding is injective and preserves the weight under restriction to the torus. Differentiating the fixedness equation shows that the image vector is fixed.

`FixedLevi.signed` assumes a lift of the original action, `DiagramTwistedSupportStatement` and the formula for the translated torus point on norm characters. If a Levi root pulls back along `δ` to a root of `J`, it proves `C.SignedRoot` for that root. Indeed, the torus map identifies the cocharacter lattice with the fixed lattice, so the support formula applies to the weight just constructed. Transporting its ambient root gives the orbit witness. The character supplied by the formula agrees with the pullback of the diagram norm by perfectness of the torus pairing. The half-root test agrees in the two coordinate systems by surjectivity on the ambient indices and on the Levi cocharacters.

This is a consequence of the fixed-weight and orbit-coordinate formalism for the descended diagram. It allows `DiagramLeviRoots.matched_of_signed` to use individual Levi root spaces even when the fixed group has additional roots.
