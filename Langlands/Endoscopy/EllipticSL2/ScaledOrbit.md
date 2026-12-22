# Rescaling the two elliptic orbital integrals

The factor $|b|$ in Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, pp. 58–59, (2.5.1), has a direct interpretation on the
[trace chart](TraceChart.md). Let $F$ be a proper normed field of characteristic
zero, $d$ nonsquare, $v$ an absolute value giving the additive Haar modulus
of every field unit, and $\mu$ Haar on $\mathrm{SL}_2(F)$. Fix $i\in F^\times$.
For a continuous compactly supported test $f$ and regular norm-one $w=a+b\eta$,
consider
$$
 v(b)\,O_\mu(f,\operatorname{scaled}(w,i/b)),
$$
where $O_\mu$ is the [integral over the group](GroupIntegral.md).
`scaledOrbit_eq` proves equality of this expression at any two such points
whose trace fibers both allow substitution of the same trace $\tau$ in $f$
at fixed first row. For locally constant tests vanishing at upper-right entry
zero, `upperChart_eventually_eq` supplies that condition near every $\tau$.

The proof first moves [diagonal conjugation](Dilation.md) by $i/b$ into the
test, giving `scaledIntegrand`. This is continuous with compact support by
properness of the regular orbit map. For $(X,Y)$ the generator row of $x$,
right translation by the lower unipotent of parameter $s$ gives the first row
$$
 (a+bX+bYs,\ iY).
$$
The substitution of trace $\tau$ and `integral_affine_scale` therefore give
$$
 v(Y)\int_F \operatorname{scaledIntegrand}(x n(s))\,ds
 = \int_F f(\operatorname{upperChart}(\tau,A,iY))\,dA.
$$
Here the same additive Haar measure occurs on both sides. The Jacobian
$v(bY)$ splits into the factor in the integrand and the outer $v(Y)$.
The right side is independent of $w$, and $Y\ne0$. Cancel $v(Y)$ and apply
[unipotent averaging](UnipotentAverage.md) with translation coordinate $X/Y$.
This argument derives the comparison from the matrix model without assigning
a group orbital integral to a singular parameter.
