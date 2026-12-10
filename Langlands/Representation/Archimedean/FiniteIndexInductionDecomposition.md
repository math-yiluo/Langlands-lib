# Finite orthogonal decomposition of Hilbert induction

`IsFiniteOrthogonalIrreducibleDecomposition` describes a finite set of
pairwise orthogonal, closed invariant subspaces with irreducible
restricted actions and a prescribed supremum.

For a unitary action, the orthogonal complement of a closed invariant
subspace is closed and invariant. Taking orthogonal complements converts
any infinite strictly decreasing chain of closed invariant subspaces
into an infinite strictly increasing chain. When the ascending chain
condition holds, well-founded induction therefore gives the
decomposition. The zero subspace uses the empty set and an irreducible
subspace uses a singleton. In the remaining case a proper nonzero
closed invariant subspace and its relative orthogonal complement are
both smaller. Their decompositions combine by taking the finite union.

The chain condition for finite-index Hilbert induction is
`not_strictMono_finiteIndexInducedAction`. It gives a finite
orthogonal decomposition of the induction of an irreducible unitary
action from a finite-index normal subgroup.

The chain condition also holds after restriction to the inducing
subgroup. Applying the same well-founded induction there gives
`exists_finiteOrthogonalIrreducibleDecomposition_restrict_finiteIndexInducedAction`
for each closed subspace invariant under that subgroup.

For two irreducible unitary actions, Schur's lemma and evaluation on a
unit vector give `‖T x‖ = ‖T‖ ‖x‖` for every bounded intertwiner `T`.
When `T` is nonzero, dividing by its operator norm gives an isometry.
Its range is closed, nonzero and invariant, hence surjective by
irreducibility. The theorem
`exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner` records the
resulting intertwining isometric equivalence.

An irreducible closed invariant subspace of the restricted induction has
a nonzero projection onto at least one coset coordinate. That projection
intertwines the subspace action with the inducing action conjugated by
the coordinate's coset representative. The normalization above yields
the unitary equivalence in
`exists_linearIsometryEquiv_of_irreducible_restrict_finiteIndexInducedAction`.
