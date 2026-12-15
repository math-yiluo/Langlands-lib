# Finite dimensionality of fine coefficients

For theta-stable data, `fineCoefficientSpace` is the complex span of the
functions $k\mapsto l(\mu(k)x)$ on the maximal compact group $K$ of the Levi,
with $\mu$ fine and $x$ a nonzero vector transforming by the inducing character.
`HasThetaStableData.finite_coefficientSpace` proves this span finite dimensional.

The argument uses a finite sampling criterion `exists_determining_set`.
Let $X\mapsto T_X$ be a real-linear family of bounded complex-linear operators
on $C(K,\mathbb C)$ indexed by the real compact Lie algebra. Suppose that
$$
\frac{d}{dt} f(k\exp(tX))=(T_X f)(k\exp(tX)).
$$
The operators have norm less than $1/2$ near zero by finite dimensionality of
the Lie algebra. Exponential charts on the compact subgroup in the ambient
units show that the points $k\exp X$ for such $X$ form a neighborhood of $k$.
Take a finite subcover and suppose $f$ vanishes at all its centers. On each
path from a center to $k\exp X$, the mean-value estimate on $[0,1]$ bounds
the final value in modulus by $\|f\|_\infty/2$. Taking the supremum gives $f=0$.

The common operators of `HasThetaStableData.coefficient_operators` give this
derivative identity on the generating coefficients by the one-parameter group
calculation, and linearity extends it to their span. Evaluation at the finitely
many centers is therefore an injective linear map into a finite-dimensional space.
