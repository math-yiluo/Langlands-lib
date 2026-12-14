# From local charts to weighted integrability

`weylDiscriminantChartReduction` proves `WeylDiscriminantChartReductionStatement`.
It assumes `HasWeylDiscriminantCharts` for every choice of Iwasawa coordinates
and Haar measure under the inner-type hypothesis.

## Weighted volume of a ball

Fix the charts and write $H_n=C(n+1)^b$. On the regular part of the ball
$\sigma<n+1$, use the weight $w=\Xi/\sqrt{|D|}$, formed by real division
and then mapped to the extended nonnegative reals. It is continuous at
every regular point. For a coordinate value $t$ in the unit ball $B$ of
$\mathbb R^m$, use the relation
$$
r(t)=\bigcup_{i=1}^{k}\pi\{y:L_i p(y)=z_i(t),\ L_i Dp(y)\text{ injective}\}.
$$
By `polynomialRegularFibreBound` the cardinality of each set before applying
$\pi$ is bounded by the same $N$ for all $n,i,t$. Thus $r(t)$ has at most
$kN$ points. Each local coordinate map $\psi$ lands in $B$ near zero by
continuity, and the lift condition puts $\varphi(s)$ in $r(\psi(s))$
there. Dividing the strict Jacobian inequality by the positive square
root gives $w(x)<H_n|\det D\psi(0)|$.

Apply `localJacobianVolumeBound` and use $k\le H_n$. The regular part of
the ball is open, so the measure with density there equals the integral
of the weight. The resulting bound is
$$
 H_n K kN\operatorname{vol}(B)\le C^2 K N\operatorname{vol}(B)(n+1)^{2b}.
$$

## The full integral

Set $a=2b$ and $r=a+2$. On the regular shell $n\le\sigma<n+1$ the
extended reciprocal agrees with the reciprocal used in the real quotient,
and $(1+\sigma)^{-r}\le(n+1)^{-r}$. The shell lies in the preceding ball.
Thus its contribution is at most $C^2 K N\operatorname{vol}(B)(n+1)^{-2}$.
The series of these bounds converges by the $p$-series test for
$\sum_{j\ge1}j^{-2}$. Nonnegativity of Cartan length puts every regular
point in a shell, and `innerTypeRegularHaar` shows that their union has
full Haar measure in the norm-one group. Restriction to this union
preserves the lower integral even though the extended reciprocal takes
value infinity on the singular set. Countable subadditivity now proves
finiteness.
