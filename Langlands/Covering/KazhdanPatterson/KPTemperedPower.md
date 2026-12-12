# Strict spectra at a maximal quotient

The module supplies the refinement argument for the existence assertion of Zou, *Local metaplectic correspondence and applications*, Lemma 3.19. It uses the Library's comparison of relative Jacquet modules on tuples with determinant in the power subgroup.

A block eigenvector gives a nonzero pure tensor by choosing arbitrary nonzero vectors in the other block modules. A tuple supported at the chosen block acts on this tensor with the same eigenvalue. The comparison identifies finite powers of representations. Take a constant eigenvector tuple on the tensor side and use a nonzero coordinate of its inverse image. The multiplicity on the tensor side is positive by the index identity in the coarse comparison.

For the prefix element of a two-block cut, the tuple belongs to the power subgroup since its single nonidentity entry is an explicit power. Embedding the lift before taking this power identifies its projection with a scalar on just the first new block of the flattened shape. The power is central in the fine Levi. Hence `prefix_eigenvalue` gives an eigenvalue on the relative Jacquet module at exactly the element required by the splitting argument.

If a factor fails the strict maximal spectrum condition, `exists_bad_cut` gives a two-block cut and an eigenvalue of norm at least one. Use the one-block shape everywhere else, where the Jacquet modules are irreducible and thus nonzero. The split produces a quotient satisfying the unit tests for a strictly longer shape. This contradiction proves `strict_of_maximal`.
