# Transport of a pole on the Levi orbit

`TransportPoleStatement` states the passage from a polynomial pole at a
fixed representative to `ParabolicMotion.WallRatio` on the measured Levi
orbit. It formalizes the change of representative in the adjacent case of
Arthur, *The local behaviour of weighted orbital integrals*, §3, pp. 237–240,
(3.3)–(3.4) and Lemma 3.1, with the symmetric correction of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. It assumes the coordinate identities described below.

Let $N$ be the parabolic motion in the earlier chamber. Write $x$ for
the Levi quotient variable, $n$ for the original radical variable and
$n'$ for the radical coordinate after `N.D.change`. Let $χ$ approach one
and eventually avoid one along the generic positions, and put $t=χ(b)-1$.
Fix a displacement $Δ_t$ and a vector function $f$ on a finite coordinate
space over the second countable nontrivially normed field $F$ with its
Borel measurable structure. Assume [Pole](FilteredPole.md) of order $k$,
so that for one scalar polynomial $u$ and one polynomial vector $P$,

$$
 P(t,Δ_t(y))=t^k u(t) f(y),\qquad u(0)\ne0,\quad P(0,\cdot)\ne0.
$$

`ParabolicMotion.WallCoordinates` supplies a jointly measurable coordinate
$z_x(n)$, and invertible linear maps $τ_x$ on the vector space, measurable
on each fixed vector. For almost every $x$ the image of radical Haar
measure under $z_x$ is absolutely continuous with respect to a finite
product of a fixed sigma-finite measure without point masses. Eventually
in $b$, almost everywhere for the original parabolic product measure,

$$
 z_x(n')=Δ_t(z_x(n)),\qquad h(n)=\|τ_x f(z_x(n))\|^s.
$$

These identities allow a projection from the whole radical to the
rank-one block. For $d$ a natural number equal to $ks$, the conclusion
is the [wall ratio](RaoHeights.md) for $χ,d,h$.

Indeed, transform the polynomial vector by $τ_x$. Its specialization at
zero remains a nonzero polynomial vector by invertibility. Its evaluation
at $z_x(n')$ is jointly measurable at each fixed parameter by finite
linear expansion, including at zero for the leading term. Use the vector

$$
 v_b(x,n')=(t^k u(t))^{-1} τ_x P(t,z_x(n'))
$$

with totalized inverse. Eventually this denominator is nonzero. The norm
of $(χ(b)-χ(b)^{-1})^k v_b$ raised to the power $s$ has the required
[polynomial ratio](RankOneLimit.md) with denominator exponent $k$. Its
pullback equals $\|χ(b)-χ(b)^{-1}\|^d h(n)$ by the pole and coordinate
identities. This argument explains the single order across the Levi
fibers without a measurability assumption on any choice of orders.
