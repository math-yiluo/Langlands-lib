# Polynomial growth of the jump factor on a ray

The comparison of chamber derivatives in Mœglin–Waldspurger, vol. 1,
I.5.2, proof of (3), pp. 122–123, calls for control of the coefficients
multiplying derivatives on a transformed Cartan. This module derives such
control for the jump formula of an ordinary connected real group.

Write $P'$ for the transformed positive system and $V'$ for the split
direction. For the wall `L`, the condition `L.OnRay y X` says that for all
sufficiently small positive $t$ the transformed lift has the form
$z(t)=y\exp(tX)$ on the rho cover. If $c$ satisfies the jump identities
`L.Factor c`, `OnRay.pole` proves
$$
  t^{\#P'} |c(t)| \le K
$$
for some nonnegative $K$ and all sufficiently small positive $t$.

## A fixed slope

`regular_split` applies `cayleySignedDenominator` at each simple wall point,
setting the tangential variable to zero. For each sufficiently small $t>0$,
the points $z(t)\exp(sV')$ are regular for all sufficiently small $s>0$.
The allowed range for $s$ may depend on $t$.

Fix one such regular point. If $\xi_\beta(y)=1$, the root $\beta$ cannot
kill both $X$ and $V'$, since then its character would still equal one at
this point. Hence $\beta(X+rV')$ is nonzero for all sufficiently small
$r>0$, by linearity if $\beta(X)=0$ and by continuity otherwise. Finiteness
of $P'$ gives a single $0<r<1$ working for every such root. This is
`OnRay.slope`.

## The denominator

Along $y\exp(tY)$, with $Y=X+rV'$, each factor of the product in the Weyl
denominator has the form $1-(a\exp(tb))^{-1}$, where $a=\xi_\beta(y)$ and
$b=\beta(Y)$. For $a=1$ its derivative at zero is $b\ne0$, so the norm of
the right difference quotient has a positive lower bound. For $a\ne1$ the
factor already has norm bounded away from zero by continuity. Both cases
give a lower bound $\varepsilon_\beta t$ for small positive $t$ with
$\varepsilon_\beta>0$. The second coordinate of the rho cover is a unit,
whose norm is also bounded below locally by a positive constant.
`denominator_lower` multiplies the bounds and proves regularity on the ray.

By exponential addition these points equal `L.along t (t * r)`. They lie on
the required shrinking segments and tend to $y$, so
`Factor.pole_of_denominator` gives the asserted estimate. Finally,
`OnRay.word` uses `exists_factor` and `Factor.word` to express a jump of
one-sided limits as a `Word` whenever the transformed derivatives are
`Word`s. This permits polynomial poles in the scalar coefficients.
