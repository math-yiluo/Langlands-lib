# A finite derivative estimate for continued weights

For a real line $x+t\xi$ in the unitary parameter space, `HasRayDerivativeBound`
requires that the derivatives of orders $0$ through $d$ of $N(x+t\xi)v$ at
$t=0$ have norm at most $M\|v\|$ for every vector $v$. Here $d$ will be the
dimension of the relative space. Order zero includes the value itself.

`DerivativeWeightStatement` takes a root set $R$, a Levi space $a$, and a
subset $A$ of roots with nonzero restriction to $a$, each supplied with an
opposite pair of normalizing factors. The unitary isomorphisms $N_S$ from a
common finite-dimensional Hilbert space have rank-one transitions and depend
real analytically on the parameter on each vector. Fix a regular direction
$\xi$, any base point $x$, and $L\geq 1$. Assume `HasHalfShiftBound` on the
closed disk of radius $1/L$, and the directional derivative bound with a
common $M\geq 0$ for all chambers. Then

$$
 \|\operatorname{continuedWeight}(x)\|\leq
 \left(\sum_S |\theta_S(\xi)^{-1}|\right)2^{|A|}(d+1)L^d M.
$$

This is an explicit version of the finite-order reduction in Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2, §5.2, p. 123,
(4)–(6), for the half-shift normalization of `ContinuedWeight`. Arthur,
*On the Fourier transforms of weighted orbital integrals*, Lemma 2.1,
pp. 173–174, (R.8), motivates the derivative hypothesis. For fixed $\xi$ it
suffices to specialize that type of operator estimate to the finitely many
powers of the directional derivative and take a common majorant. The
statement does not establish (R.8) for representations of a real group.

The reduction works by replacing the normalized operators on each vector by
their Taylor polynomials of degree $d$. After division by $t^d$ the errors tend
to zero. The scalar correction times the polynomial extends to the disk, so
the real limit removes the pole of the combined sum and a circle bound gives
the displayed constant. This argument also allows singular base points for
the original scalar factors.
