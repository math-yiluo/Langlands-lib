# Transporting the factors in the star sign through a change of generator

The product in `kpStarSign` is indexed by the monic irreducible factors of the characteristic polynomial. To compare two such products one can use an isomorphism of the two polynomial quotient algebras. The generators need not correspond.

For polynomials $P\mid\chi$, `kpFactorProjection` is the canonical projection from $F[X]/(\chi)$ onto $F[X]/(P)$. Given an $F$-algebra equivalence $e$ from $F[X]/(\psi)$ to $F[X]/(\chi)$, `KPFactorCorresponds` pairs $P\mid\chi$ with $Q\mid\psi$ if some equivalence from $F[X]/(Q)$ to $F[X]/(P)$ intertwines the projections via $e$.

`KPStarFactorTransportStatement` assumes $\chi$ and $\psi$ are monic and separable over a field. If two sign functions agree on corresponding monic irreducible factors, then their products over the respective normalized factors agree.

## Proof

`exists_kpFactorCorresponds` takes the image of the class of $X$ under $e$ and the projection to the field $F[X]/(P)$. Its minimal polynomial $Q$ is irreducible, monic and divides $\psi$. Evaluation gives an injective homomorphism from $F[X]/(Q)$ to $F[X]/(P)$, surjective since its composite with the projection from $F[X]/(\psi)$ is surjective. Thus the factors correspond.

Correspondence is symmetric upon inverting both equivalences. Uniqueness follows because corresponding quotient maps have the same kernel after transport, and monic polynomials dividing one another are equal. `kpStarFactorTransport` uses uniqueness to obtain mutually inverse choices. Separability makes both factor multisets free of repetitions, so reindexing the finite product proves the result.
