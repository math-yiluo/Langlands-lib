# The height-zero inverse transform on the spherical line

`SL2Check.sphericalStatement` proves `SphericalStatement`. For $|z|<1$ the
geometric series gives
$1+\frac23\sum_{n\ge 0}z^{n+1}=(3-z)/(3(1-z))$. Call the rational expression
$c(z)$ and put $L(z)=2/((1-z)(3-z))$. The quotient rule gives
$(c\circ g)'(1)=g'(1)L(z)c(z)$ for $g(1)=z$ with $z\ne 1,3$.

For $z\notin\{0,1,3,1/3\}$ apply this identity to $zr$, $(zr)^{-1}$ and
$zr^2$ as functions of $r$. The opposite family has value one at $r=1$.
The product and quotient rules give its derivative there as
$zL(z)+z^{-1}L(1/z)$. Clearing denominators yields $2W(z)$ with
$W(z)=4z/((z-3)(3z-1))$. Both denominator factors are nonzero on the
unit circle by taking norms, so $W$ is differentiable there even at $z=1$.

For $0<R<1/3$ the closed disc of radius $R$ avoids both poles of $W$.
By the complex mean value theorem, `traceValue_mean_mul` gives the circle
mean of $Wg$ as $W(0)g(0)=0$ for any $g$ differentiable on that disc.
Apply this with
$g=1$. Inversion preserves $W$ and the
unit-circle averaging measure. Rescaling to radius one therefore gives
the same mean on the reciprocal circle.

On the unit circle split $W$ as $F(z)+F(1/z)$ where
$F(z)=-1/4-z/(2(3-z))$. Continuity gives circle integrability of each term.
Inversion and the mean value theorem give the sum of the means as
$2F(0)=-1/2$. Both displaced means vanish, so their combination with
coefficients $a,1-a$ vanishes for every complex $a$. This agrees with the
compact coefficient of `normalizedTrace`, since the derivative of the
constant normalized member is zero.
