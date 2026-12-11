# The inducing representation inside the restriction of a constituent

Let \(H\) be a finite-index normal subgroup of \(G\), and let \(\pi\) be a
topologically irreducible unitary action of \(H\) on a complex Hilbert space.
`finiteIndexInducedIdentityEvaluation` evaluates a vector in the induction
at the identity coset and applies \(\pi(a^{-1})\), where \(a \in H\) is the
chosen representative of that coset. The correction makes the evaluation
intertwine the restricted action with \(\pi\).

`exists_originalConstituent_restrict_finiteIndexInducedAction` shows that every
nonzero closed \(G\)-invariant subspace of the finite-index induction contains a
closed \(H\)-invariant subspace unitarily equivalent to \(\pi\).

The proof uses the coordinate model in `FiniteIndexHilbertInduction` and the
finite orthogonal decomposition upon restriction in
`FiniteIndexInductionDecomposition`. Translating a nonzero vector by a suitable
coset representative gives a vector with nonzero identity coordinate. Since the
restricted irreducible subspaces span the given subspace, the corrected
evaluation is nonzero on at least one of them. Normalizing the restricted
intertwiner yields the linear isometric equivalence.
