# Testing the regular open on a one-point scheme

`Langlands.Ngo.lieRegularGeometric` proves `LieRegularGeometricStatement`.
Let $t$ be the unique point of $T$, let $x : T \to \mathfrak g$ be the
family, and write $r$ for the rank of the full character lattice of the
pinned torus. We use topological Krull dimension throughout.

The split pinning supplies smoothness of $G$ over the ground field, hence
local finiteness of type. Thus `ActionStabilizer.fibreDimension` identifies
the dimension of the stabilizer `fibreGroup b x` over $T$ with that of the
fibre of `stabProj b` over the residue field of $x(t)$. This comparison
works even when $T$ is nonreduced. After rewriting by this equality, the
condition that the dimension is $r$ is precisely membership of $x(t)$ in
`lieRegularSet p b`. The open `lieRegular p b` is its interior, so
`lieRegular_subset` gives the forward implication for any action $b$.

For the converse, assume `GoodCharacteristic k p.base` and that $b$
represents the adjoint action. `Chevalley.dominance` supplies a conjugate
of a toral vector whose image is generic in the Lie algebra. By
`rank_le_stabilizerDimension_of_dominance`, every stabilizer fibre then has
dimension at least $r$. The equality locus is therefore the sublevel set
where the dimension is at most $r$. It is open by
`isOpen_lieRegularSet_of_rank_le`, so `lieRegular_eq_of_isOpen` identifies
it with its interior. This gives the equivalence at $x(t)$.
