# Products using only the flags of a path

This is a local form of the normalized Weyl product calculation for the two length-three paths of AGIKMS, Theorem 6.5.1, Steps 1 and 2. Each `Vertex` gives coordinates in a space of induced sections. All inducing representations act on the same vector space. The parabolics and the actions can change from vertex to vertex.

`Arrow.ofIdentity` uses the intertwining property of a given identification acting by the identity on vectors to recover equality with the transported action. `Arrow.weyl_eq` checks the target coordinates by evaluating sections. `Arrow.through` multiplies representatives and scalars in order and retains the family of the first vertex.

For two consecutive arrows `Arrow.Tests` uses one multiplication identity on the three parabolics pulled back to the first Levi and one conjugation identity on the last pair. `tests_of_flags` derives the tests from multiplication on a set containing the triple and the usual same-Levi conjugation formula. The proof of `compatible` uses `naturalAt_iff` to express conjugation as an equality of intertwining maps and applies `FlagLiftProducts.product` with the literal lift product.

`Chains.paths` applies the normalized product law twice on each side. The two resulting direct operators agree by equality of the representative products, the scalar products and the entry of the initial same-Levi family at the final pullback. In particular the last comparison is reflexive for a common initial family. This calculation is conditional on the indicated same-Levi identities and the identification of the six individual operators. It uses no family at the final vertex.
