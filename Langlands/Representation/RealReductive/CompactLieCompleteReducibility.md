# Reductivity and invariant complements for the compact Lie algebra

The positive dagger trace form restricts to the real compact Lie algebra \(\mathfrak k_0\). There the dagger acts by negation. The restricted form is positive and symmetric, and the adjoint of the action of \(X\) is the action of \(-X\). The positive adjoint form theorem gives `hasCentralRadical_realKAlgebra`.

`kAlgebraComplexificationEquiv` identifies \(\mathbb C\otimes_{\mathbb R}\mathfrak k_0\) with the compact subalgebra in the complexified Lie algebra. The map is onto the base-change subspace by construction and is injective by flatness over \(\mathbb R\). The bracket formula on pure tensors shows that the map is a Lie equivalence. Centrality of the radical survives scalar extension and this equivalence, giving `hasCentralRadical_kAlgebra`.

`exists_kAlgebra_invariant_complement` applies Weyl complete reducibility to a finite-dimensional representation of that compact Lie algebra with semisimple action of each central element. It turns the action homomorphism into a Lie module structure and returns the underlying linear subspace of a complementary Lie submodule. This supplies the invariant complement criterion for the compact tensor argument in Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 462–464.
