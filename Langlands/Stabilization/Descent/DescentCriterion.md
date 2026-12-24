# Testing the constructed element for descent

`DescentCriterionStatement` gives the group calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.7, pp. 891–893, (12)–(14) and the choice of local factors for the
representative $y$. It uses `DescentInclusion` and its `Localization`
from the double class description of VII.7.5. We identify the smaller
groups with their images when writing products.

Write $d_\theta(t)=t\theta(t)^{-1}$ and $\partial t(\sigma)=t\sigma(t)^{-1}$.
The intended map $\pi:S\to G$ is the simply connected covering onto the
derived subgroup, with $z=z'$ central. Assume equivariance of $\pi$,
that $\theta$ fixes $I$ pointwise, and that $Z(G)^\theta\subset Z(I)$.
Suppose $\partial Y_{\rm sc}=\alpha\delta$, with $\pi\alpha$ valued in $I$,
$\pi\delta$ in $Z(I)Z(G)$, and
$$
d_\theta(\pi\delta(\sigma))=d_\theta(\sigma(z)z^{-1})
$$
as in (5). Then $Y=z\pi(Y_{\rm sc})$ lies in $Y^\star$, with boundary
in $\pi\alpha(\sigma)Z(I)$ at each $\sigma$.

For each place, `Localization.Factors` uses projected elements, so that
$x,k,g,h$ here stand for the images of $x_v,k_{{\rm sc},v},g_{{\rm sc},v},
h_{{\rm sc},v}$ under the local covering. Assume that $z$ stays central,
that $z,b,a,x$ belong to an abelian subgroup $T$ whose $\theta$-fixed
points lie in the smaller group, and that $d_\theta(bax^{-1})=d_\theta(z)$
as in (8). The local image of $\pi(Y_{\rm sc})$ is $mxkgh$ by (11).
Here $m$ lies in the smaller group, $bk$ belongs to the prescribed set
of allowed representatives, $ag$ and $h$ are rational, and $a$ commutes
with $k$. These assumptions allow the representative set to be the
singleton at the distinguished places and the compact choices elsewhere.

The conclusion gives `meets` at every place. For any global $j\in I$
and rational $g'$, it also gives $\xi\in T^\theta$ with
$z=\xi x^{-1}ba$, and yields the local decomposition
$$
y=jYg'=i(bk)t,\qquad i=jm\xi,\qquad t=(ag)hg'
$$
with rational $t$. The restriction of $\partial y$ is $\partial(i(bk))$.
Any local subgroup containing $j,z,m,x,b,a$ contains $i$, which gives the
pointwise implication used for integrality on p. 893. The hypotheses on
centres, tori, rationality and the input identities are explicit. This
statement does not supply their geometric verification or the choice of
a representative with central boundary.
