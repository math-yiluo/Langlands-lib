# Finiteness of generic families from principal projection traces

`Langlands.KazhdanPatterson.KPGenericFamilyFiniteStatement` concerns a family indexed by $ι$ of tuples of admissible representations over a finite set $T$ of nonarchimedean local fields $F_v$. At each place the group is a locally split central cocycle extension of $GL_{r+1}(F_v)$ by the $n$th roots of unity, with $n$ nonzero in $F_v$. Every component has nonzero Whittaker space for some unitary additive character. Fix compact open subgroups $S_v$ on which projection is injective.

Write $d_i(m)$ for the product over $v$ of dimensions of fixed vectors for the intersections of $S_v$ with the preimages of principal congruence subgroups of level $2m$. Let $q_v$ be the residue cardinality and $e=(r+1)r$. Suppose there is a real constant $C$ such that at arbitrarily large natural numbers $m$ the complex series of $d_i(m)$ is summable and

$$
\left\lVert\sum_i d_i(m)\right\rVert \le C\prod_v q_v^{me}.
$$

Then $ι$ is finite, including repetitions in the count.

## Proof

`kpGenericFamilyFinite` derives the assertion from `kpGenericPrincipalBound`. Choose positive levels $j_v$ whose congruence subgroups lie in the images of $S_v$. Each tuple eventually contributes at least $Q(m)=\prod_v q_v^{(m-j_v)e}$, using truncated subtraction. For large $m$ the product in the upper bound equals $A Q(m)$ with $A=\prod_v q_v^{j_v e}$.

The elementary lemma `finite_of_principal_growth` applies these eventual estimates to any finite subset simultaneously. If the family were infinite one could choose a subset of cardinality greater than $CA$. At a sufficiently large level satisfying the upper bound, nonnegativity of the real parts bounds the subset sum by the norm of the total sum. Cancelling $Q(m)>0$ gives a contradiction. This argument allows the onset of the lower estimate to vary with the tuple.
