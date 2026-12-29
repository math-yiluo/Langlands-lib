# Adapting all simple root maps at once

`adaptedPinning` proves `AdaptedPinningStatement`. It implements the
choice of simple vectors from the weak Chevalley system in Kaletha,
*Covers of reductive groups and functoriality*, §3.1, after (3.1.1).

First, `PinnedDualGroup.exists_scale_rootHom` compares two nontrivial
root homomorphisms $y,z$ of the same ambient coroot weight.
`exists_lieVector_of_isDualRootHom` gives polynomial curves and nonzero
Lie vectors whose images under the kernel differential are their
velocities. Injectivity of the weight map puts both vectors in the
same root space. `rootLine` identifies it with a line over $\mathbb C$.
Using the first vector as basis, write the second as $c$ times the
first. The scalar $c$ is nonzero. Substituting $cX$ for $X$ in each
matrix entry of $y$ multiplies its degree-one coefficient by $c$.
Linearity of the differential therefore identifies the velocity of
$r\mapsto y(cr)$ with that of $z$. `Repin.eq_of_velocity_eq` identifies
the two curves on every parameter.

Take the algebraic family supplied by `weakChevalley`. Each simple
map of the subgroup is nontrivial by injectivity and is also a root
homomorphism of the ambient group by subgroup inclusion. The ambient
coroot criterion gives an index $k$ with that weight. Apply the scalar
comparison to the subgroup map and the matrix of the algebraic
parametrization at $k$. At parameter one this yields a prescribed
nonzero argument of the subgroup map for each simple root.

By `simpleValues_surjective` a single torus point realizes these
arguments on the simple coroots. Its conjugation has the required
effect by the root weight law. The algebraic unit points agree up to
inversion with the given weak system by uniqueness. Finally this
conjugation preserves the subgroup and fixes its torus pointwise.
Conjugating each Galois representative as well preserves both its
torus action and its permutation of the newly chosen simple maps.
