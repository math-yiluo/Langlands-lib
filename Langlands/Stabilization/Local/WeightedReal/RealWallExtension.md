# Extending polynomial families from chart samples

Let $Y$ parametrize points $(h_y,x_y)$ in a real height space times a finite dimensional real space $V$. The algebra `chartAlgebra T h x` consists of evaluations on $Y$ of functions in `wallAlgebra T V`. Its generators come from smooth functions of height, linear spatial coordinates and reciprocal linear forms of the finite root set $T$. This allows the chart to cover only part of the product.

`RealWallExtensionStatement` assumes that $0\notin T$ and every linear coordinate of a family $p_y$ in a finite dimensional normed real space belongs to this algebra. For all sufficiently small regular $H$, suppose the points $x_y$ with $h_y=H$ and $b\leq\|p_y\|\leq B$ cover a subset of a fixed compact set of additive Haar volume at least $c$, with $b,c>0$ independent of $H$.

Then a smooth function $W$ on the whole product agrees with $p_y$ at **all** chart points of sufficiently small regular height. On an ordinary neighborhood of zero, each spatial slice of $W$ is nonzero somewhere and satisfies `PolynomialOnLines` with a common degree bound. This includes height zero. The theorem prescribes no values on a singular fiber of $Y$.

This is a derived criterion for the vector polynomials in Arthur, *The local behaviour of weighted orbital integrals*, §§3 and 6, pp. 236–239 and 252–253. Lift a finite list of coordinates to expressions on the whole product. `RealWallAlgebraStatement` supplies a common denominator and degree bound, and the samples give the hypothesis for `RealWallDivisionStatement`. The criterion leaves the existence of samples as a geometric condition.
