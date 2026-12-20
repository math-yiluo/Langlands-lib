# Prime congruences for weighted fixed point counts

Let $A$ be finite and $\sigma$ an endomorphism satisfying
$\sigma^{\ell^n}=1$ for some $n\geq 0$ and a prime $\ell$. Suppose that
$w\colon A\to\mathbb C$ is invariant under $\sigma$ and takes values in
an additive subgroup $B$ of $\mathbb C$. Then `weighted_fixed` gives

$$
 \sum_{a\in A}w(a)-\sum_{a\in A^\sigma}w(a) = \ell b,
 \qquad b\in B.
$$

This is a weighted version of the fixed point congruence used in
`Langlands.Ngo.Counting.LatticeComparisonProof`. It is derived by applying
Mathlib's `Equiv.Perm.card_fixedPoints_modEq` on each weight fibre.
Indeed, $\sigma$ restricts to that fibre, and induction on the exponent
shows that every power of the restriction is the corresponding restriction
of the power. The fixed points of the restricted map are equivalent to the
fibre of the restricted weight on $A^\sigma$. This proves the two fibre
cardinalities congruent modulo $\ell$ (`fiber_card`). For each value $i$
in the finite range of $w$, write the difference as $\ell k_i$ with
$k_i\in\mathbb Z$. Grouping both sums by weight gives the asserted formula
with $b=\sum_i k_i i$, which belongs to $B$ by closure under integral
linear combinations.

`OrbitSum B ℓ` packages a finite set, its endomorphism of order dividing a
power of $\ell$, and such a weight. Its `total` and `fixed` are the two
sums. `fixed_eq` identifies the second with a sum on any finite set equipped
with a weight-preserving bijection to the fixed points. `error` gives the
displayed formula when $\ell$ is prime.

By `of_orbit_sums`, if for all sufficiently large primes these two counts
are $f(\ell)$ and $x$, and $B$ is fixed and finitely generated, then
`PrimeDescent f x` holds. The clearing factor in that definition is $1$.
The finite sets and exponents can vary with $\ell$. Applications to orbital
integrals require separate identifications of both counts and a uniform
subgroup containing the weights.
