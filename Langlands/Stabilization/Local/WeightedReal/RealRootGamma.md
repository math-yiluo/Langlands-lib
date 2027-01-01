# A uniform strip bound for the real root gamma quotient

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§1.10, p. 23, proof of (5), and §5.2, p. 123, after (6), isolates the
following possible factor of the quotient of opposite normalizing factors
at a real place, in the complex coroot coordinate $z$.

$$
 \frac{\Gamma(z/2)\Gamma((1-z)/2)}{\Gamma(-z/2)\Gamma((1+z)/2)}.
$$

`realRootGammaRatio` uses the recurrence in the two unshifted gamma
functions. The factors $z/2$ and $-z/2$ give a minus sign. This expression
is regular at zero and takes the value $-1$ there.

`RealRootGammaStatement` asserts that for $|\Re z|\le 1/4$ the regularized
function is analytic at $z$, has the displayed value away from zero and the
stated value at zero, and has modulus one whenever $\Re z=0$. On the whole
strip its modulus is at most $\exp(8|\Re z|)$. In particular this bound is
independent of the base point on the imaginary axis. It controls this factor
on the small complex disks used for `HasHalfShiftBound` in `RationalWeight`.

The explicit estimate is derived here for the scalar part of the compact
type bound. In Euler's limit formula one can pair consecutive denominator
factors. With $a=2k+2$, $b=2k+1$, $k\ge 0$, the factors to bound in modulus
have the form

$$
 \frac{(a-z)(b+z)}{(a+z)(b-z)}.
$$

The difference of the squared moduli of numerator and denominator is
$4\Re z\,(ab-|z|^2)$. The squared modulus of the denominator is at least
$(ab+|z|^2)^2/4$ on the strip. Thus the factor costs at most
$\exp(8|\Re z|/(ab))$, and the sum of the reciprocal products $1/(ab)$ is
at most one by telescoping. Waldspurger uses moderate growth of derivatives.
The numerical strip and bound above are auxiliary estimates for the disk
method. Identification of the scalar factors for a particular representation
is a separate question.
