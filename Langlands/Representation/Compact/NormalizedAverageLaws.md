# Transport and products of normalized averages

Write $e_A$ for `normalizedAverage ρ hρ A hac ha` on a smooth representation
of a topological group $G$ over a field $k$. Each subgroup being averaged
is compact and has invertible pro-order in $k$. This extends the elementary
projector calculations in `Langlands.Representation.Parahoric.Average` to
these coefficients and to arbitrary ambient groups. The underlying projector
is modeled on G. Henniart and M.-F. Vignéras, *Representations of a reductive
p-adic group in characteristic distinct from p*, arXiv:2010.06462v3, §3.1,
p. 7 and §3.3, p. 8, last paragraph (registered source
`henniart-vigneras-2010-06462-v3`, PDF SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`).
The identities below are derived from the projector laws in `NormalizedAverage`.

## Transport

Let $q:G\to H$ be a homomorphism taking $A$ onto $D$, and let the linear
map $f$ satisfy $f\rho(g)=\sigma(q(g))f$ for all $g$.
`normalizedAverage_transport` proves $f e_A=e_D f$. Indeed $e_D f$ is
constant on each $A$-orbit, hence takes the same value on its average.
Also $f e_A$ takes values in the $D$-fixed subspace. Applying these facts
to $e_D f e_A$ gives the identity. For continuous $q$ the image inherits
invertible pro-order via `InvertibleProOrder.map`, using the surjection
from $A$ onto its image.

`normalizedAverage_conj` takes $q$ to be conjugation by $g$ and $f=\rho(g)$,
so $\rho(g)e_A=e_{gAg^{-1}}\rho(g)$. The variant
`normalizedAverage_conj_of_map_eq` accepts an identified conjugate subgroup.
In particular `normalizedAverage_normalizer` gives commutation for $g$ in
the normalizer of $A$.

## Products

For $B\le A$, `normalizedAverage_of_le` proves $e_A e_B=e_A$ by right
invariance and `normalizedAverage_of_le'` proves $e_B e_A=e_A$ since the
image of $e_A$ is fixed by $B$. For $C\subseteq AB$,
`normalizedAverage_insert` gives $e_A e_C e_B=e_A e_B$ since
$e_A\rho(ab)e_B=e_A e_B$ for every $a\in A$ and $b\in B$.
If $C$ contains both factors as well, the two absorption formulas simplify
the left side to $e_C$. This is `normalizedAverage_product`.

In this last case $C=AB$ is compact by continuity of multiplication.
`InvertibleProOrder.product` proves the pro-order condition directly.
Any finite continuous quotient $Q$ of $C$ is a product $XY$ of the images
of $A$ and $B$. Their orders are units. The left coset space $Q/Y$ is a
single $X$-orbit, so its size divides $|X|$. Hence $|Q|=[Q:Y]|Y|$ is a
unit. Neither normality nor uniqueness of factorization is needed.
`normalizedAverageProduct` uses these facts to form $e_C$ given just the
hypotheses on the factors and the factorization. Its equality with the
composition $e_A e_B$ is `normalizedAverageProduct_eq_comp`.
