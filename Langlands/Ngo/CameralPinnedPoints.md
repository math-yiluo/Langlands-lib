# Pinned automorphisms on centralizer points

For a split pinning and an automorphism $d$ of its based root datum, `turnTest` changes a test algebra by precomposing its structure map with the action of $d^{-1}$ on the invariant ring. `turnMap` retains the underlying ring map. The identity on the ring then satisfies `OverEquiv` for transport back by the inverse root datum automorphism.

For a section equivariant under $d$, `turnPoint` sends a point of the split stabilizer to the point over this changed test obtained by applying the pinned lift of $d$. Equivariance of the adjoint action follows on affine points by the vector point description and functoriality of the adjoint representation. `Fibre.change` thus gives the required homomorphism. Forgetting to the ambient group detects equality by separatedness of the Lie vector scheme. Applying this injectivity to the two composites proves naturality in the test.
