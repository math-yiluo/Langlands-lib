# Holomorphic evaluations and limits of polynomial exponentials

For points $z_n$ of an open set $U\subseteq\mathbb C^d$,
`HasHolomorphicRows` means a matrix can be written as
$A_{nj}=c_n(f_j(z_n))$, where each $f_j$ is a holomorphic tuple on $U$.
The tuples have the same finite length and the $c_n$ are arbitrary complex
linear forms. This is the matrix obtained, for example, by testing linear
combinations of a common finite list of holomorphic families against
functionals indexed by $j$.

Suppose $z_n\to p\in U$. Consider matrices $M(k)$ of this kind for each
natural number $k$. The forms and tuples may depend on $k$. Assume that
each sequence $M_{nj}(k)$ is sampled at $v+kw$ from a polynomial exponential
with a uniform bound $l$ in `IsPolyExpWithin`. The possible values of
$\exp(\lambda(w))$ for its exponents $\lambda$ belong to
$$\{1\}\cup\{a_i(n)b_i(j):i\in J\},$$
where $J$ is finite and $a_i(n)b_i(n)\ne 1$ for all $i,n$.
`no_diagonal_polyExp_limit` rules out an entrywise limit $L$ with
$L_{nj}=0$ for $n>j$ and $L_{nn}\ne0$ for all $n$.

## Proof and origin

This is a consequence of `uniform_eventual_relations` and the shift
annihilator from `IsPolyExpWithin.exists_seqShift_annihilator`. It applies
to pairings for which each exponential base splits into a factor from each
argument. No convergence assumption on the factors is needed.

Write $S$ for the forward shift in $k$ and put
$$D_{nj}(X)=\Big(\prod_{i\in J}(X-a_i(n)b_i(j))\Big)^l.$$
At each $k$, the matrix with entries $D_{nj}(S)M_{nj}(k)$ still has the
required representation. Subtraction uses direct sums of tuple spaces,
and a separated product can be absorbed into the linear form and the tuple.
Applying these operations repeatedly implements the shift polynomial.

Each entry after this operation is killed by $(S-1)^l$, since the original
annihilator divides $(X-1)^lD_{nj}(X)$. Its limit is $D_{nj}(1)L_{nj}$ by
the finite shift formula. A convergent sequence with vanishing $l$-th
forward difference is constant, by induction on $l$ applied to the first
difference. Thus already at $k=0$ the resulting matrix vanishes below the
diagonal and has nonzero diagonal. Its columns vanish eventually, so
`HasHolomorphicRows.uniform` forces all its sufficiently late rows to
vanish. This contradicts the diagonal condition.
