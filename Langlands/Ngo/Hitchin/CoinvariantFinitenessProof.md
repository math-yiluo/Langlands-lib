# Finite lattice coinvariants and fixed vectors

`Langlands.Ngo.Hitchin.coinvariantFiniteness` proves
[`CoinvariantFinitenessStatement`](CoinvariantFiniteness.md). The proof
restricts the integral representation to the finite subgroup $H$ and writes
$Q=M_H$ for its coinvariants. Only $H$ needs to be finite.

## The integral criterion

Write $N=\sum_{h\in H}\rho(h)$ and let $q:M\to Q$ be the quotient map.
`finite_iff_norm_eq_zero` proves that $Q$ is finite exactly when $N=0$.
Right translation permutes the summands, so $N\rho(h)=N$.
`Coinvariants.lift` therefore gives a map $Q\to M$ sending $q(m)$ to
$N(m)$. If $Q$ is finite, its order kills every class and hence every
$N(m)$. Torsion freeness of $M$ forces $N=0$.

Conversely, if $N=0$, then
$$
0=q(N(m))=\sum_{h\in H}q(\rho(h)m)=|H|\,q(m).
$$
The map $q$ is surjective and $|H|$ is positive, so $Q$ is torsion. It is
finitely generated as a quotient of $M$, and `Module.finite_of_fg_torsion`
gives finiteness.

`norm_eq_zero_iff_no_fixed` identifies $N=0$ with $M^H=0$. Left translation
shows that every $N(m)$ is fixed. On a fixed vector $m$ the norm equals
$|H|m$, and multiplication by $|H|$ is injective on the lattice.

## Extension to a field

Suppose $M^H$ contains a nonzero vector. In `no_fixed_of_baseChange`,
`Submodule.smithNormalForm` supplies bases for $M^H$ and $M$ in which the
inclusion is diagonal. Choose a basis vector of $M^H$. Its image is $a e$
for a basis vector $e$ of $M$ and a nonzero integer $a$. The identity
$a\rho(h)e=ae$ implies $\rho(h)e=e$ by cancellation in $M$. Thus
$1\otimes e$ is fixed in $k\otimes_{\mathbb Z}M$ and is nonzero because it
belongs to the extended basis. The cancellation occurs over the integers,
so this works even if $a$ maps to zero in $k$. Consequently, vanishing of
field invariants implies $M^H=0$ and hence finiteness of $Q$.

For the converse, finiteness of $Q$ gives $N=0$.
`no_fixed_baseChange_of_norm_eq_zero` applies `LinearMap.baseChangeHom`
to this equality. The sum of the extended operators is zero. On a fixed
tensor $t$ the sum equals $|H|t$, so $t=0$ when the image of $|H|$ in $k$
is nonzero. This is the only step that requires the order condition.
