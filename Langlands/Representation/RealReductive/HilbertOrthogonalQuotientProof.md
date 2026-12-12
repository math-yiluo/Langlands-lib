# Exactness for the orthogonal Hilbert quotient

The proof of `hilbertOrthogonalQuotient` applies `harishChandraQuotient` to orthogonal projection
and to the inclusion of the orthogonal complement. Equivariance of projection comes from the
compressed action. Its kernel is the original subspace, which identifies the kernel of the
induced map on Harish-Chandra vectors by pullback.

For a \((\mathfrak g_\mathbb C,K)\)-submodule, `harishChandra_orthogonalQuotient_ker_closure`
uses `topologicalClosure_map_invariant` to obtain the closed invariant Hilbert subspace.
`topologicalClosure_map_comap_eq` recovers the original submodule from its intersection with
Harish-Chandra vectors, identifying the kernel of the quotient map.

The inclusion of a closed invariant subspace induces an injective map of
Harish-Chandra modules. Compact finiteness is detected by this inclusion, since
an injective equivariant map identifies the orbit spans. Admissibility identifies
these compact-finite vectors with the Harish-Chandra vectors.

An involutive twist preserving the subspace gives twists of the subspace and
quotient actions. Its compression to the subspace acts by restriction, and
projection onto the orthogonal complement intertwines the original twist with
its quotient compression. This transports the twisting and involution identities.
