# Restricting Cartier series to denominator grids

Consider the truncated series ring `Langlands.DieudonneCovectors.CartierSeries.C p R`
for a commutative ring $R$ and prime $p$. A series $x$ is `Projectable` if
its constant term is one and for some nilpotent ideal $I$ and $\delta>0$,
all coefficients with exponents in $(0,\delta)$ lie in $I$. The condition is
closed under multiplication. Indeed, one may take the sum of the two ideals
and the smaller of the cutoffs. The constant term multiplies, and at least
one factor of each nonzero convolution term at a small positive exponent
comes from a small positive exponent.

The following comparisons are derived from the convolution formula of
`CartierSeries` and the uniform finite dependence of `ArtinHasseSupport`.
For each $N$, take the ordinary series with coefficient of degree $j$ equal
to the original coefficient at $j/p^N$.

* For arbitrary $x,y$ and any fixed rational $q<p$, `eventually_grid_mul`
  proves agreement of the product of the sampled series with the coefficient
  of $xy$ at $q$ whenever $q$ is on a sufficiently fine grid. There are only
  finitely many relevant pairs of exponents for $q$, and the first entries of
  these pairs eventually all lie on the grid. The ordinary antidiagonal sum
  then equals the Hahn convolution by reindexing.
* For projectable $x,y$, any ring map from the $p$-adic integers to $R$,
  and fixed $i$, `Projectable.eventually_coord_mul` proves agreement of the
  Artin–Hasse coordinates at index $p^{N-i}$ for all sufficiently large $N$.
  The product of the sampled series and the sample of $xy$ have a common
  reverse well-ordered support bound and small-exponent ideal. Thus only
  finitely many coefficients need comparison, all at exponents at most
  $1/p^i<p$.
