# Integration by parts in the weighted Jacquet integral

`jacquetRadicalTransfer` uses a one-parameter group of **left** translations
of the integration variable. First `integral_deriv_zero` proves that if
$H,D$ are integrable, $D$ is continuous, and the derivative of $H(a(t)n)$ at
zero is $D(n)$ for every $n$, then $\int D=0$. The group law gives the
derivative $D(a(t)n)$ at every time. Its integral in absolute value over the
group is constant by left invariance, so Fubini applies over $0<t\leq 1$.
Integrating in time first gives $H(a(1)n)-H(a(0)n)$, whose integral vanishes
by the same invariance. Integrating in space first gives $\int D$.

Write $w$ for the cell representative. For an opposite nilradical direction
$X$, `flow` constructs $a(t)=w\exp(tX)w^{-1}$ in the cell domain and applies
`subgroupCharacterDifferential` to get $\chi(a(t))=\exp(tz)$ for some fixed
$z$. Under this translation $g=n^{-1}w$ becomes $g\exp(-tX)$. The derivative
of $f$ along this curve is $f'(g)$ for another adjoint polynomial $f'$ by
`isRightDerivClosed_adCoeffAlgebra`. For the section value, `derivative_value`
applies the continuous functional $H\mapsto\eta(H(1))$ to the Lie derivative
of $\pi(g^{-1})F$ in smooth induction. The inverse character contributes
$-z$ times its value.

The product rule in `weighted_deriv` thus gives the tangent density minus
the ordinary density of weight $zf-f'$. Continuity of this difference follows
from joint continuity of translation, continuity of the Lie derivative in
smooth induction and continuity of the scalar factors. The assumed absolute
convergence of the three densities now allows the integral argument above.
