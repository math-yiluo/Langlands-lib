# A compact type satisfying the grading bound

`VoganCompactType.MeetsGradingBound` asks that `HasGradingBound` hold on the entire space of a compact type for the inclusion of the complexified compact Lie algebra in the ambient complex Lie algebra. This internal condition packages the estimate for use on compact root generators.

`VoganLieResolution.exists_compactType_of_gradingBound` starts from any nonzero subspace of a pair module that is stable under the compact Lie algebra and satisfies the bound. It produces an occurring compact type in universe zero satisfying the same bound.

Let $U$ be the largest invariant subspace satisfying the bound. Local finiteness follows from pair compatibility. For each group element, the two adjoint actions and the group action on the module give compatible automorphisms, so `gradingSubspace_map` proves that the whole compact group preserves $U$. Also, if an idempotent $p$ commutes with the compact Lie algebra action, then $2p-1$ is an involution commuting with it. Applying the same lemma with identity adjoint actions shows that $2p-1$, and hence $p$, preserves $U$.

Choose a nonzero vector in the given subspace and a compact projection detecting it via `VoganCompactType.exists_projection`. The composite of projection and inclusion is such an idempotent by the compact differential identities. Thus the preimage of $U$ under the inclusion contains the nonzero projected vector. This preimage is stable under both compact actions, so irreducibility makes it the entire compact type. Applying the inclusion to each tested eigenvector gives the bound, since the inclusion has a left inverse.
