# Radial equations at maximal standard parabolics

`MaximalRadialStatement` gives a common adapted frame for the elliptic
operator used in discrete spectral counting. Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, p. 1206,
sum $I_\nu(c^V,0,f_V)$ over all pairs $(\nu,c^V)$. They discuss omitting a
separate sum over the imaginary-part parameter in X.5.2, p. 1207.
The Library additionally groups the terms by $\|\operatorname{Im}\nu\|$
in `FixedRadius`. The radial equation is an internal step toward absolute
convergence at each fixed radius. It combines the split gradient calculation
with the radial identity and the finite exponent theorem for automorphic
functions.

Fix the induction data, in particular the compact $K$. For any standard
family, take a parabolic $Q$ with exactly one relative simple root. Assume
Iwasawa decomposition with $K$ at $Q$ and the minimal parabolic and maximal
compactness on the Levi groups in the family. Then there is a number $w>0$
such that the projected frame satisfies `HasEllipticRadialPart` on every
line with velocity $w$ times the relative coroot of $Q$. Neither the ambient
relative rank nor the dimension of the Levi is restricted. The frame is
chosen before the family, and $w$ is chosen before any spectral data.

For an eigenrow represented at finite level $U$, let $\psi$ be its constant
term along $Q$. Write $c(t)=b+tw$ in the single coroot coordinate and let
$u_t$ be `heightSection` of $\psi$ at that height. `MaximalHeightEquation`
gives automorphy and split equivariance of these sections. If $s$ is the
eigenvalue and $A$ the slice elliptic operator for the projected frame, then
$$
  (A u_t)(g)=s u_t(g)+\frac{d^2}{dt^2}u_t(g)
$$
for every $g,t$. Finite right periods in $U$ whose adelic images lie in $K$
are preserved. At $g=j(m)k$ with $m$ in the norm-one Levi and $k\in K$, the
value is $\sqrt{\delta(c(t))}\,\psi(x(c(t))g)$, where $j$ is the Levi map,
$x$ the relative split point and $\delta$ the split coordinate density.

In every complex submodule containing the line, `HasRadialFamily` gives an
exponential polynomial at each evaluation, with common finite rates and
degree bound. This applies in particular to the full space of functions.
Membership in a square-integrable inducing submodule requires a further
estimate.
