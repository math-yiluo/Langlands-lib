# A local coordinate criterion for the reciprocal Weyl denominator

Write $H={}^0G$ for the norm-one group, $D$ for the Weyl discriminant,
$\sigma$ for Cartan length and $\Xi$ for the spherical function attached
to the given Iwasawa coordinates. Fix a Haar measure $\mu$ on $H$.
`HasWeylDiscriminantCharts` is the following sufficient condition for
the weighted integral estimate.

Take finite-dimensional real normed spaces $E,F$ in the universe of the
ambient algebra, a map $p:E\to F$ polynomial in every linear coordinate,
and an arbitrary map $\pi:E\to H$. Fix $m\in\mathbb N$, $K,C>0$ and
$b\ge0$. For every $n\in\mathbb N$ there must be at most $C(n+1)^b$
pairs of maps $L_i:F\to F$, $z_i:\mathbb R^m\to F$, with $L_i$ linear.
For each regular $x\in H$ with $\sigma(x)<n+1$ there must be an index
$i$ and maps $\varphi:\mathbb R^m\to H$, $\psi:\mathbb R^m\to\mathbb R^m$
satisfying the following conditions.

* $\varphi$ is continuous, sends zero to $x$ and sends neighborhoods of
  zero to neighborhoods of $x$. For all measurable $T$ in some neighborhood
  of zero, $\mu(\varphi(T))\le K\operatorname{vol}(T)$.
* For all $t$ near zero there is $y\in E$ with $\pi(y)=\varphi(t)$,
  $L_i p(y)=z_i(\psi(t))$ and $L_i\circ Dp(y)$ injective.
* $\psi$ is $C^1$ at zero, $\|\psi(0)\|_\infty<1$ and
  $$\Xi(x)<C(n+1)^b\,|\det D\psi(0)|\sqrt{|D(x)|}.$$

`WeylDiscriminantChartReductionStatement` asserts that if the charts exist
under the inner-type hypothesis for every choice of Iwasawa coordinates
and Haar measure, then `WeylDiscriminantWeightIntegrableStatement` holds.
It leaves the construction of the charts as a separate geometric problem.

The criterion comes from representing many coordinate branches by the
same polynomial equations. At a fixed coordinate value, the possible
source points for a given index are images under $\pi$ of regular points
in one fibre. The uniform polynomial fibre bound and the local Jacobian
volume estimate therefore suggest a bound of order $(n+1)^{2b}$ on the
integral of $\Xi/\sqrt{|D|}$ over the regular part of the length ball.
The extra inverse power of $1+\sigma$ can then make the shell estimates
summable.
