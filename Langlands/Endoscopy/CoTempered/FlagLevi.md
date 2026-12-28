# The inducing member of the sorted representation

This is an internal step in the selected standard module argument for AGIKMS, Theorem 6.5.1, p. 114. It concerns the coarse parabolic and the upper row before applying the reordering operator.

For a highly non-tempered realization, the ordered GL representation is the finite external tensor of the segment models in the chosen enumeration. Each is an admissible irreducible by the definition of its class. Schur's lemma supplies the scalar endomorphisms for the finite tensor irreducibility theorem. The same tensor is admissible, so a second application of Schur's lemma gives irreducibility after tensoring with the actual residual packet member. Pullback along the Levi group equivalence and the small inducing-space chart now give `inducing_irreducible` for the specified coarse representation.

`upperJacquet` applies the opposite Jacquet functor to the full change of values from the induction by stages. `SeparatedJacquetPieces.transport` carries the support filtration and every auxiliary composition series along such an equivalence. The graded intertwiners transport the two possible distinguished pieces and preserve the very same separating elements and eigenvalues on all other factors.

Consequently `jacquet_of_separation` needs only one filtration on the full induction by stages, independent of the operator factorization and paired action. It uses the given equality of standard parabolics, opposite decomposition, closedness, adjunction and separated filtration. The standard equivalence is the one induced by the small chart. No existence of that filtration or of the local packet realization is asserted here.
