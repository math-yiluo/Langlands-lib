# Compact averages of trace coefficients

`Langlands.Analysis.exists_traceAverage_le_of_coefficient` transfers a bound for matrix coefficients to trace coefficients. Let $K$ be a compact subgroup of a second countable topological group, with finite Borel measure $\nu$ on $K$. Write $A$ for averaging over $K\times K$ by left and right multiplication using $\nu\otimes\nu$. Suppose a strongly continuous isometric representation on a complex Hilbert space satisfies
$$
 A|\langle w,\pi(\cdot)v\rangle|(x)\le \varphi(x)\|v\|\|w\|.
$$
For each trace-class $T$, the trace coefficient $g\mapsto\mathrm{tr}(\pi(g)T)$ is continuous and its absolute value has average at most $C_T\varphi(x)$ for some $C_T\ge 0$.

Factor $T=UV$ by `traceClassFactorization`. Cyclicity from `hilbertSchmidtProductTrace` expresses the trace as a sum of coefficients with vectors $Ue_i,V^*e_i$ in a single Hilbert basis. The products of their norms are summable by Hilbert–Schmidt basis independence and the bound by the sum of squares. Their sum serves as $C_T$. The series converges uniformly, and the sum of the absolute values on the compact product converges in the continuous function norm. Integration is continuous there by the map to $L^1$, so the inequalities for finite partial sums pass to the limit. This argument allows arbitrary Hilbert basis index sets.

`coefficientAverage_le_of_dense` permits checking the hypothesis for $v$ in a dense set with arbitrary $w$. The integral depends continuously on $v$ by local domination by $\|w\|(\|v_0\|+1)$ near $v_0$.
