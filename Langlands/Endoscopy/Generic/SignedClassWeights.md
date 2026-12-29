# Local transfer factors for a regular signed class system

`SignedClassWeightsStatement` gives a necessary and sufficient condition
for the signed transfer sum to be represented on a specified self-dual
Lie row, on tests whose regular dilations are supported in a small chart.

Use the signed inverse transpose twist $\theta$ on $G=\mathrm{GL}_{n+1}(E)$,
where $E/F$ is a finite extension of a characteristic-zero nonarchimedean
local field, with an involution over $F$ and compatible complete
ultrametric norms. As in `SignedRegularComparisonStatement`, take
topological embeddings $\iota:H\to G$ and $i:T\to M_{n+1}(E)$ onto the
fixed group and the skew matrices, with the conjugation action. Use the
locally compact second countable totally disconnected Hausdorff group
$H$ with two-sided Haar measure $\nu$ and the finite-dimensional ultrametric
normed $F$-space $T$. Take an exponential chart $e$ at zero, a unitary
additive character $\psi$, the nondegenerate product trace pairing $\beta$
with field trace, and commutators $d_x$. Set $r=\dim_F\ker d_z$ and
$d_0=\dim_F(T/\ker d_z)$ at the opposite unit shift $i(z)$.

For $a$ the Haar modulus of multiplication by two and $X,Y$ the upper
and lower moving spaces, write $\delta=a^{\dim_F(X\times Y)}$ and
$\tau=a^{\dim_F Y-\dim_F X}$ with natural subtraction. Assume the tensor
map $P$ satisfies `TwistedFibers` with factor $\delta$ on a set containing
the chart target. Fix a test $u$ of integral one for the regular Haar
measure $\mu$ on $G$.

There is an arbitrarily small open neighborhood $U$ of zero in the chart
source with the following property. Take twisted data $D$ normalized for
$\mu$ whose representatives give a class system for $N$. Fix $\gamma$,
$t\in F^\times$, $c\in\mathbf C^\times$ and $v$ with $t^2v$ in the chart
source and $i(v)$ of separable characteristic polynomial. For every
representative $y$ at $\gamma$ assume $y\theta(y)$ and $\iota(e(t^2v))^2$
have the same characteristic polynomial. Let the terms of $B$ have
self-dual centralizer mass one and represent once each the $H$-orbits of
points whose matrix is conjugate over $E$ to $i(v)$.

Give $B$ the weights $w_j\Delta_1(b_j)$ at its representatives $b_j$,
where $\Delta_1$ is the square root of the residue normalized absolute
value of the commutator determinant modulo the kernel. Write $B'$ for this
row. For all tests $\varphi$ whose regular dilation of degree $d_0$ by $t$
is supported in $U$, the full twisted transfer sum on the tensor lift of
this dilation equals
$$
 c\frac{\sqrt\tau}{\sqrt\delta}|t|_F^{-2r} B'(\varphi),
$$
with $|t|_F$ the Haar modulus, **if and only if** the following conditions
hold for every $x\in Hb_j$ with $t^2x\in U$. Put $g=\iota(e(t^2x))$.

* If $N(\gamma,g)$ fails, then $w_j=0$.
* For every representative $y$ at $\gamma$ and $p$ with
  $p^{-1}y\theta(p)=g$, the twisted square-root discriminant $\Delta(y)$
  is nonzero. There is a unique local volume coefficient $m$, it is
  positive, and
  $$D.\mathrm{factor}(\gamma,y)=w_j\Delta(y)c\sqrt\tau\,m.$$
  This coefficient multiplies the self-dual volume on $\ker d_x$ to
  give the `D.centralizerMeasure` volume at $y$ of
  $\{u:p^{-1}up\in\iota(e(S))\}$ for every sufficiently small compact
  open $S$ in that kernel.

The criterion follows by isolating individual closed orbits on the open
set of allowed test supports. In the regular comparison, each visible
orbit then contributes at most one representative by the class system
property. The centralizer volume is independent of the choice of lift.
No condition on $w_j$ is needed for orbits missing the scaled chart.
