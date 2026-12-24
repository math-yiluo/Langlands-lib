# The two spherical contours for SL₂ over ℚ₃

Use the spherical unit and length normalization of `SL2Shell`. The symmetric
family is that of J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §§1.4 and 2.7, in particular p. 39. For the two displaced
integrals use Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.3 and VIII.1.8(5), pp. 938–940 and 954.

The following explains the scalar model used in `SphericalStatement`.
Averaging over $K$ projects onto fixed vectors. In the compact picture of
normalized induction an invariant section is constant on $K$. Its value at
one must be fixed by the inducing character on the diagonal units. Hence
only the unramified line contributes. Put $z=\chi(3)$. The integral-ball
contribution to the opposite intertwiner is one. On the shell $|x|=3^m$,
$m>0$, the diagonal entry used to evaluate the inducing section has norm
$3^{-m}$, as follows by using the upper triangular decomposition of the
lower unipotent. The section contributes $3^{-m}z^m$ and the shell has
mass $3^m(1-1/3)$. This gives `shellSum`. These coordinate identifications
explain the definitions. The Lean statement starts with the shell sum.

Write $c(z)=(3-z)/(3(1-z))$. On the line, $\mu(z)^{-1}=c(z)c(1/z)$.
Let $s$ be dual to the positive length coordinate, so that the half-shift
multiplies $z$ by $r=e^{-s/2}$. The upper member of the family is one and
the opposite member is

$$
 B(z,r)=\frac{c(z)c(1/z)}{c(zr)c(1/(zr))}\frac{c(zr^2)}{c(z)}.
$$

The two chamber denominators give $(1-B(z,e^{-s/2}))/s$. Its value at zero
is $\partial_rB(z,1)/2$. The statement evaluates the shell sum for $|z|<1$,
checks the value and derivative of $B$ for $z\notin\{0,1,3,1/3\}$, and gives
the resulting regularized expression

$$
 W(z)=\frac{4z}{(z-3)(3z-1)}.
$$

It is differentiable everywhere on the unit circle, including $1$. At
$t=2$ the height is zero and the unramified character is trivial on $t$.
Thus the ordinary inverse coefficient is the circle mean of $W$, equal to
$-1/2$. Both displaced means, of radii $0<R<1/3$ and $1/R$, vanish.
The compact coefficient therefore vanishes for any complementary weights.

J. Arthur, *The invariant trace formula I. Local theory*, pp. 335, 338 and
340–342, uses normalized operators. Between the normalized spherical lines
the opposite family is constant one. `normalizedTrace` takes its derivative
in the same coordinate. The comparison in the statement is for the compact
coefficient, where both conventions give zero.
