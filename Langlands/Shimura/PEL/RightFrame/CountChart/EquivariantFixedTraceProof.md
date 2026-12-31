# Transfer of fixed-vector trace relations

`exists_equivariantFixedTrace` supplies a finite set of irreducible admissible representations for one smooth admissible complex representation $V$ with an equivariant endomorphism $u$. For compact open levels $I\le K$, the set is chosen before the labels $t_d\in G$ and the finitely supported coefficients $a_d$. If the given linear combination of raw $I$-level traces recovers the dimension of the $K$-fixed space on each member of this set, then

$$
\operatorname{tr}(u_K)=\sum_{d\in\operatorname{supp} a} a_d\operatorname{tr}(D_I(t_d)\circ u_I).
$$

`equivariantFixedTrace` proves `EquivariantFixedTraceStatement` by taking the union over the finite index set. Restricting a relation on the union to each set gives the formula for all the specified representations and endomorphisms with exactly the same $a$. Existence of an interpolating family is a separate question.

## Exactness and normalization

`trace_heckeOperator_comp_fixedVectorsMap_add` applies to a short exact sequence of smooth representations with compatible endomorphisms. At a compact open level $J$, injectivity on invariants follows from injectivity on the representations. The middle equality of range and kernel uses `fixedVectorMap_exact` from `Langlands.Representation.Smooth.Admissibility.ExactProof`. Surjectivity uses `Compact.fixedVectorSurjectivity` from `Langlands.Representation.Compact.SurjectivityProof`. Admissibility of the middle term gives finite dimension there and hence at both ends. The maps `fixedVectorsMap` are the same restrictions of intertwiners used in those exactness results.

Each vertical endomorphism on invariants is followed by `LevelHecke.heckeOperator` at $J,g,J$. In the convention of `Langlands.Shimura.LevelHecke` this sums the ordinary actions of $kg$ over $k\in J/(J\cap gJg^{-1})$. Compatibility of the endomorphisms and `LevelHecke.fixedVectorsMap_heckeOperator` give the two commuting squares needed by `PositiveTraceForms.trace_eq_add_of_exact` from `Langlands.LinearAlgebra.PositiveTraceForms`.

At $J=K$ and $g=1$ the operator is the identity by `LevelHecke.heckeOperator_self`. Thus the left side is additive with no volume or index factor. At $J=I$ and $g=t_d$ additivity applies term by term on the right. `transfers_extension` takes the union of the two finite sets for a subrepresentation and its quotient and combines the two equations by these trace identities. This argument does not require a splitting.

## Two inductions

The proof is an internal application of `Langlands.Covering.KazhdanPatterson.KPFixedLevelInduction`. Its cofinality condition holds because $I\cap H$ is compact open for each open subgroup $H$, which is closed. The case $\dim V^I=0$ uses `fixedVectors_antitone` from `Langlands.Representation.Smooth.FixedVectors.OrderProof` to deduce $V^K=0$. The empty set then suffices.

1. For $u=c\,\mathrm{id}$, apply `kpFixedLevelInduction` at $I$. In the irreducible case take the singleton consisting of the given representation, even when its $K$-fixed space is zero. By `LinearMap.trace_id` and linearity, multiplication of the assumed equation by $c$ proves the desired relation. Scalar maps commute with every inclusion and projection, so `transfers_extension` gives the extension step.
2. For general $u$, proceed by strong induction on $\dim V^I$. If this dimension is positive, `Module.End.exists_eigenvalue` gives an eigenvalue $c$ and a nonzero eigenvector of $u_I$. Take the full subrepresentation $N=\ker(u-c\,\mathrm{id})$ in $V$, using `Representation.IntertwiningMap.ker`. It is stable under $u$, and `Submodule.mapQ` descends $u$ to $V/N$. The intertwining law on the quotient follows by lifting a representative. `kpLevel_admissible` gives admissibility of both terms. The chosen eigenvector gives $\dim N^I>0$, so `kpLevelDimension_add` gives $\dim(V/N)^I<\dim V^I$. Use the scalar result on $N$, the induction hypothesis on $V/N$, and `transfers_extension` once more.

Only the invariant spaces need to be finite dimensional. The same eigenvalue may occur again on the quotient. No diagonalization of $u$ or finite-length hypothesis on $V$ enters either induction.

## Specialization and dependencies

For `GeneralLinear (r+1) L.Carrier`, the singleton Levi congruence subgroup lies in the spherical subgroup by `GeneralLinear.BlockShape.leviCongruenceSubgroup_le_integral` in `Langlands.Group.GL.LeviCongruenceSubgroup` and `Conductor.principalLevelSubgroup_zero`. The two compactness proofs are `GeneralLinear.BlockShape.isCompact_leviCongruenceOpenSubgroup` and `Unramified.sphericalOpenSubgroup_isCompact`. With these levels, the theorem accepts `diagonalUnits (uniformizerDiagonal v d.val)` as labels indexed by strict weights. No regularity assumption is used in the transfer.

The transitive axiom sets of `trace_heckeOperator_comp_fixedVectorsMap_add`, `exists_equivariantFixedTrace` and `equivariantFixedTrace` each consist of `propext`, `Classical.choice` and `Quot.sound`.
