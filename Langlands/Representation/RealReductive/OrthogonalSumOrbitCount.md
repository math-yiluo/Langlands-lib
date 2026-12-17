# Counting full summands by orbits on a normal subgroup

Let $H$ be normal in the topological group $G$. For a family of Hilbert
representations of $H$, `PairwiseNonconjugate` says that no member is
equivalent to any $G$-conjugate of a member at a different index. The
conjugated action at $h$ uses $ghg^{-1}$.

Suppose a unitary representation $\pi$ has finite orthogonal decompositions
into irreducibles on $G$ and on restriction to $H$. The theorem
`IsOrthogonalSumOf.card_le_of_pairwiseNonconjugate` bounds the size of
any selection of pairwise nonconjugate restricted summands by the number
of summands on $G$, counted with multiplicity. Neither decomposition need
be multiplicity-free.

This is a Hilbert space argument for the orbit count in Clifford theory.
First, `exists_equivalent_conjNormal_of_common_occurrence` considers an
irreducible unitary representation $\rho$ of $G$ and two irreducible
unitary representations of $H$ with nonzero bounded intertwining maps
$A,B$ into its restriction. The common kernel of the operators
$B^*\rho(g)$ is closed and $G$-invariant. It is proper because $B^*$ is
nonzero, so it vanishes by irreducibility. Consequently $B^*\rho(g)A$
is nonzero for some $g$. The adjoint intertwining identity makes this an
intertwiner to the conjugate of the second representation. The unitary
Schur lemma gives the equivalence.

For each selected restricted summand, compose its embedding with the
adjoints of the full summand embeddings. At least one composite is
nonzero because the images of the full summands span the space. Choose
one such full index. Two selections with the same chosen index would
occur in the restriction of the same irreducible and hence be conjugate up to
equivalence. The resulting map of indices is injective, yielding the bound.
