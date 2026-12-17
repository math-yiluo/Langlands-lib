# Spin action on skew endomorphisms

`EllipticClifford.adjoint` is conjugation on `EllipticKilling.algebra m` by the vector representation of `Spin m`. This gives the action required by the relative position arguments in `RealEllipticPositionStatement`.

For the pairing of opposite axes the transpose sends the entry at $(i,j)$ to the entry at $(\bar j,\bar i)$. Reindexing the middle summation by the exchange of opposite axes proves that this operation reverses products. By `EllipticCorner.inverse_entry` it takes the vector matrix of $g$ to that of $g^{-1}$. On a skew endomorphism it acts by negation. Combining these three identities shows that conjugation preserves skewness, so `ofMatrix` gives an element of the same Lie algebra. Injectivity of the matrix map and the representation law prove the action identities for the scoped instance `adjointAction`.

`realization` combines this equivariance with the raising property of the two shear subgroups for the grading and its negative. Detection of conjugates in the opposite subgroup uses paired elimination and the regular trace from `RealEllipticElimination`. For positive rank, `vectorData` also supplies the torus action, injectivity of the torus embedding, the pinning and the triviality of the vector kernel on each shear subgroup. The construction is internal to this paired model.
