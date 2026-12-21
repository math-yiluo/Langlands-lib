# The inner orbital integrals in centralizer descent

`IwasawaFiberStatement` gives the finite expansion in `MovingOrbit.Outer`
for one representative $g$ when the weights come from Iwasawa heights.
It is a conditional formulation of the separation of variables in
Arthur, *The local behaviour of weighted orbital integrals*, §6,
(6.1)–(6.2), pp. 250–252, for the modified family in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. This module states the result without proof.

Let $j:D(F)\to G(F)$ be the map of `CentralizerHeightData`, identified
with a topological isomorphism onto the intermediate subgroup $H$. Denote
by $P$ the moving ambient orbit. At $j(x)g$ require its weight, wherever
the test is nonzero, to be the modified twisted weight with parameters
$c\,t(h)$, for $h$ sufficiently near one in general position. Assume the
root projections, positive orthogonal negatives, face sections and
coefficient functions of `IwasawaChangeStatement`.

For each face $Q$ and each Levi space $J$ in its descent support, set
$V$ equal to the selected centralizer face. `IwasawaPiece` requires an
inner orbit $W$ and a Levi orbit $W_0$ in a parabolic chart. The test on
$W$ is Schwartz–Bruhat and on the moving conjugacy classes agrees with
the pullback of the ambient test along $x\mapsto j(x)g$. The character
is restricted by $j$, continuous and trivial on the radical. The external
scalar is the ambient one. The inner integrand must be integrable for
the specified inner quotient measure. The points, measures, Jacobian,
Levi character, compact constant term and radical cover are as in
`MovingOrbit.Parabolic`.

Every $x$ must have coordinates $mnk$, with $m$ the image of a Levi
element $l$, $n$ in the chart radical and $k$ at the centralizer compact
level. For the coarser twisted Iwasawa data $T$ at $Q$, require $j(mn)$
to be a product of a $Q$-radical element and a Levi element. Require
$mnm^{-1}$ to lie in every centralizer chamber radical above $V$. In
these coordinates on the nonzero test locus the two weights must satisfy

$$
v_{W,h}(mnk)=v_{W_0,h}(l) f_Q(H^T_Q(j(k)g)),\qquad
v_{W_0,h}(l)=w_V(H_D(m),\alpha,t(h)),
$$

where $w_V$ is `retainedWeight`. The conditions on the moving points,
scalars, integrability, tests along conjugacy classes and weights are
eventual. Existence of these charts and the displayed coordinate formulas
are hypotheses.

The compact coefficient is continuous by right invariance of the coarser
height under the open level, continuity of $j$ and continuity of $f_Q$.
Thus each $W$ supplies a member of `parabolicTerms`. Applying
`IwasawaChangeStatement` in the chosen factorizations changes the two
factors to the projected height change and the retained weight at $x$.
After multiplying by the test and character the equality also holds on
the zero locus. The resulting fiber is the sum of the inner integrands
with coefficients $\omega_P(g) d_{Q,J}$, where $d_{Q,J}$ is `dDescent`
for the face and Levi space. The finite sum uses a common neighborhood
of the central parameter and the coefficients are independent of it.
