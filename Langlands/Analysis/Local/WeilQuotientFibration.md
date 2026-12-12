# Disintegration of a homogeneous space over an abelian quotient

Let $q:G\to D$ be a continuous surjective homomorphism to an abelian group,
$J=\ker q$, $T$ a closed subgroup, and $Y=q(T)$ closed. Use second countable
locally compact Hausdorff groups and two-sided Haar measures.
`IsWeilFibration` records Weil projections for $G\to D$ and $T\to Y$,
compatible measures on $T\backslash G$ and $Y\backslash D$, and compatible
measures on the fibres $R_g\backslash J$, where $R_g=g^{-1}(J\cap T)g$.
The measure on $R_g$ must be the transport of the kernel measure for
$T\to Y$. The fibre inclusion is $\iota_g(R_gj)=Tgj$.

For every nonnegative measurable $u$ on $T\backslash G$,
`IsWeilFibration.exists_lintegral` gives a measurable function $b$ on
$Y\backslash D$ satisfying

$$b(Yq(g))=\int_{R_g\backslash J} u(\iota_g(z))\,d\omega_g(z),
\qquad \int b\,d\beta=\int u\,d\nu.$$

The first identity holds for every $g$. Lift $u$ by multiplying its pullback
by a normalizing density along $T$. For the resulting function $f$ on $G$,
let $a(q(x))$ be the integral of $f(xj)$ over $J$. Then $b$ is the average
of $a$ along $Y$. The first identity follows from `lintegral_fibre`, which
applies `IsBalancedAverage.lintegral_eq` to $F(t,j)=f(tgj)$. The second
follows by Weil integration for the projection and the base quotient.

The inclusions are continuous by quotient descent. For compact $K$ lift it
to a compact set $C$ in $G$. If $Tgj=Tc$ with $c\in C$, the element
$t=gjc^{-1}$ lies in $T$ and $q(t)$ lies in the compact set
$Y\cap q(g)q(C)^{-1}$. Lift this compact set through the quotient of $T$
to a compact set $L\subseteq T$. Replacing $t$ by a lift in $L$ changes
$j$ by a left factor from $R_g$. Hence $\iota_g^{-1}(K)$ is a closed
subset of the compact image of $J\cap g^{-1}LC$.

These are consequences of Weil integration and compact lifting for quotients,
formulated for the multiplier projections in the similitude group products
of Kottwitz (1986, §4, pp. 249–250) and Clozel (1990, §6.1, pp. 282–285).
