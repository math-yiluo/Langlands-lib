# The half-angle change of variable

This is a direct scalar calculation for real rank two. If the normalized target has trace $t$ and skew entry $w$, write $L=\sqrt{t^2+w^2}$. The function `halfProfile f t w` is
$$
 \frac{\sqrt{L+t}}{2L} f(L-2).
$$
For $L>0$ the weight is $\cos(\theta/2)/\sqrt{2L}$ for the principal angle of $(t,w)$. The nonnegative branch here describes scalar integrals. Choosing signs on a covering group requires separate data.

The origin of the weight is the substitution `halfSub` given by $w=u\sqrt{u^2+2t}$. On $u>r$ with $r\ge0$ and $r^2+2t\ge0$, this maps increasingly onto the ray above `halfSub t r`. Squaring gives $L=u^2+t$, and differentiation gives the reciprocal of the weight. `halfProfile_integral` applies the change of variables on the open ray, allowing the derivative to be singular at its endpoint. The result is the integral of $f(u^2+t-2)$ on $u>r$.

For $t\ge0$, `halfProfile_split` takes $r=0$ and uses evenness and the Haar integral formula for norm profiles on the real line. For a normalized determinant-one source of trace $s$ with $s^2\le4$, its square has trace $t=s^2-2$. `halfProfile_elliptic` substitutes $r=\sqrt{4-s^2}$, so that the target ray begins at $\sqrt{4-t^2}$ and the source integrand is $f(u^2+s^2-4)$. These are equalities of Bochner integrals under the Mathlib convention for nonintegrable functions.
