# Finite dependence and stabilization of Artin–Hasse coordinates

Let $p$ be prime, let $a\colon\mathbb Z_p\to R$ be a map to a commutative
ring, and let $F\colon\mathbb Q\to R$. Assume the support is contained in
$S$, partially well ordered for the **reverse** order on the rationals, and
$F(q)$ lies in a fixed nilpotent ideal $I$ for $0<q<\delta$, where $\delta>0$.
For each $N$ form `Langlands.ArtinHasse.grid p N F`, the power series with
coefficient $F(j/p^N)$ at degree $j$.

`grid_stable` proves that for each fixed $i$, the Artin–Hasse coordinate
of this series at degree $p^{N-i}$ is eventually constant as $N$ increases.
This result is derived from the weighted products in `ArtinHasseWeights`.
No condition on $F(0)$ is needed.

## Uniform finite dependence

`Controlled S I δ w f` expresses the same support and ideal conditions on
the positive coefficients of an ordinary series, interpreting degree $j$ as
exponent $jw$. For any fixed total exponent $q$, `finite_control` gives a
finite set of exponents that determines the coordinate for all such series
and all positive steps $w$ with $nw=q$ for a positive integer $n$.

Indeed, if $I^k=0$, a term of length $L$ and total exponent $q$ vanishes
when $q+k\delta\le L\delta$. Induction on the list proves membership in
$I^k$ by counting factors with exponent below $\delta$. This bounds the
length of every nonzero term independently of the step. The set of sums
of at most that many elements of $S$ remains partially well ordered in the
reverse order. Splitting a sum into one entry and the remaining entries
therefore puts each possible entry in the projection of a finite
antidiagonal. Equality on this finite set suffices by `coord_congr`.
`Controlled.mul` also gives support and ideal bounds for a product by
convolution.

## Comparing adjacent grids

Take $q=1/p^i$. Every member of the controlling finite set that occurs on
any grid occurs on all sufficiently fine grids. Hence the grid at $N+1$
and the series at $N$ expanded by $X\mapsto X^p$ agree on all controlling
indices for large $N$. The expansion is still controlled. Now `finite_control`
and `coord_expand` identify successive coordinates, giving stabilization.
