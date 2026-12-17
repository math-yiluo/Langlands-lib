# Counting degrees in the principal grading

The two counts in this module are derived from the toral Jacobian formula and the graded Borel decomposition. They explain the equality of sums needed in the proof of the slice isomorphism in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9. No identification of the individual degrees with exponents is required.

## The invariant generators

Write $d_i$ for the positive degrees of the toral generators in lattice coordinates. `degree_count` uses `ToralJacobianStatement` and `toralRootPrime`. The square of the Jacobian is a nonzero constant times the product of all root differentials. Each factor is nonzero by primality and homogeneous of ordinary degree one by expansion in the base changed lattice basis. Consequently the Jacobian is nonzero. Comparing homogeneous degrees on the two sides gives
$$
2\sum_i(d_i-1)=|\Phi|.
$$
Here $\Phi$ is the full root index set, including both signs.

## The principal centralizer

Let $r_n$ be the dimension of the height-$n$ component of the Lie algebra and $c_n$ the dimension of its intersection with the centralizer of the pinned raising vector. `PrincipalBorelStatement` gives $c_n+r_{n+1}=r_n$ for $n\geq0$. Taking $N$ larger than the Coxeter bound gives $r_N=0$. Summing the recurrence, and then summing it with weight $n$, gives
$$
\sum_{0\le n<N} c_n=r_0,\qquad
\sum_{0\le n<N} n c_n=\sum_{1\le n\le N} r_n.
$$
`finrank_principalGrade_zero` identifies $r_0$ with the full character rank. For positive heights `finrank_principalGrade` counts the corresponding roots. Every root has nonzero height, and reflection in itself sends it to its negative. Pairing heights by this permutation shows that twice the second sum is $|\Phi|$.

`graded_basis` joins bases of the finitely many nonzero pieces. The resulting family spans by the supremum description, and its cardinality is the dimension, so it is a basis. Reindexing by the character rank, `centralizer_basis` supplies heights $h_j\geq0$ with $2\sum_j h_j=|\Phi|$. The shifted weights $h_j+1$ are positive even for the central directions. The argument includes the empty root system.
