# Spectra of split torus representations

`root_of_spanning` considers a matrix acting by a scalar on each member of a spanning family of subspaces. A root after extending scalars gives a nonzero left eigenvector. If the root differs from every image of a specified scalar, this eigenvector annihilates the image of each subspace under scalar extension. Induction on the supremum of the subspaces then shows that it annihilates all standard basis vectors, a contradiction.

Apply this argument to the character spaces of a split torus, which span by `iSup_characterSpace_eq_top_of_isSplitTorus`. The point matrix acts by the value of the character, and its tangent matrix acts by the infinitesimal coefficient of the character on the dual number point. This identifies the corresponding roots after any further field embedding.
