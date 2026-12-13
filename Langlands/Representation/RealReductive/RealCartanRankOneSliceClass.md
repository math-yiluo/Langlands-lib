# Weighted class functions on the rank-one exponential slice

By `boundarylessExponential_eq_exp` in [ExponentialComparison](ExponentialComparison.md),
the intrinsic exponential in the slice agrees with the group exponential.

For a fixed point $a$ of the slice construction, `weightedSliceValue` multiplies
$\theta(a\exp X)$ by the square root of the slice coordinate density at $(0,X)$.
When $\theta$ is constant on conjugacy classes, this value is invariant under
the adjoint action of the centralizer of $a$. Indeed the first coordinate stays
zero, the second transforms by the ambient adjoint, and
`fixedExponentialSliceDensity_adjointCoordinates` preserves the density.

At a single real root wall, take the common central coordinate $z$ and the triple
coordinates $(u,v,y)$. For $u>0$ and $q=uv+y^2\ne0$, let $t=\sqrt{|q|}$.
`rankOneCartanRay` chooses $(0,0,t)$ when $q>0$ and $(t,-t,0)$ when $q<0$.
`weightedSliceValue_eq_cartanRay` uses `exists_adjoint_rankOneNormalVector`
in the wall triple to evaluate the weighted class function at that ray, with
$z$ unchanged.

`eventually_rankOneWallDerivative_eq_of_cartanRay` assumes the weighted
quadratic eigen-equation near zero and an integral representation there by
the weighted class function on tests supported in $u>0$, $q\ne0$, using the
linear model measure of `HasRankOneSliceIntegral`. Assume locally in $(z,q)$
that $t$ times the weighted ray value is $F(z,t)$ on the split side and
$N(z,t)$ on the compact side, with smooth $F,N$. Then their first normal
derivatives at zero agree for all $z$ near zero. The proof restricts the
distribution to a ball where the ray identities apply by continuity of the
projection. Dividing by $t$ on the support of each test gives exactly
`rankOneWallDensity`, so `eventually_rankOneWallDerivative_eq_of_exponentialSlice`
applies. The integral representation and ray identities are hypotheses.
