# Averaging small tests and cancelling the Fourier phase

`OrbitPhase.exists_test_average` separates the radius on which a test must
be concentrated from the radius on which its translates will be averaged.
Fix a regular point $z$, a neighborhood $V$ of $z$ and $R>0$. All distances
below are taken in finite Lie coordinates with the maximum norm.

The group `ballGroup` consists of rational points acting isometrically and
moving $z$ by at most $R$. The ultrametric triangle inequality gives closure
under composition, and isometry gives closure under taking inverses. Every
member preserves the closed ball of radius $R$ about $z$.

By `RegularLocal.eventually_regular` we can take an open coordinate ball
$U$ about $z$ of radius $0<s\le R$ inside $V$ consisting of regular points
with the same discriminant factor as $z$. This ball is clopen and compact
by ultrametricity and local compactness of the field. Its Haar measure is
finite and positive. The indicator divided by its measure defines a test $f$
with integral and integral of the norm both equal to one.

Every translate of $f$ by `ballGroup` is the same multiple of the indicator
of an open ball of radius $s$ centered in the larger closed ball. The map
from that compact set of centers to functions is locally constant, since
centers at distance less than $s$ give equal balls. It has finite range. We
average over the distinct translates, which are permuted by the group.
The average $h$ is invariant, has integral of the norm at most one, and has
support inside the union of the translates. Regularity and the discriminant
factor are invariant under conjugation, so the properties of $U$ persist on
this support.

`J_hat_translate` uses equivariance of the Fourier transform and right
invariance of the measure on the stabilizer quotient at each fixed regular
$y$. For the translate $v\mapsto f(g^{-1}\cdot v)$, the integrand on this
quotient is the right translate by $g$ of the original integrand. Thus the
Fourier orbital integral is unchanged. Convergence gives the linear
functional `DensityReduction.exists_dual_J` so the same equality holds for
the average. This argument compares no measures at different base points.

Finally `hat_zero` records the cancellation mechanism. Suppose a conjugation
by $g$ preserves $h$ and multiplies the phase at frequency $w$ by a constant
$\zeta\ne1$ on its support. It multiplies the entire Fourier integrand by
$\zeta$, also at points where the test vanishes. Invariance of the self-dual
measure under conjugation then gives $\widehat h(w)=\zeta\widehat h(w)$,
forcing vanishing.
