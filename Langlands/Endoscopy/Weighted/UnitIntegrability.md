# Integrability of the intermediate weights at a fixed shift

`UnitIntegrabilityStatement` gives sufficient conditions for absolute
convergence of all the intermediate integrals used in `UnitDeformation`.
This is a derived criterion for Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–186 and II.1.5,
pp. 194–196. It uses the separation of variables of `OuterQuotient`,
related to Arthur, *The local behaviour of weighted orbital integrals*,
§6, pp. 250–251. Here the intermediate subgroup for integration in
stages is the original Levi. The statement is conditional and this
module gives no proof.

## A single weight

Let $Z\subset H\subset G$, with $Z$ fixing the point $p$. Use the
compatible Haar and quotient measures of `OuterMeasures`, including
$j:M\simeq H$ carrying $A$ onto $Z$ with the specified measures. The
groups are locally compact, Hausdorff and second countable. Suppose the
character $\omega$ is trivial on $Z$ and the compact open level $K$.
The test $f$ is invariant under conjugation by $K$ and the weight $v$
is left $H$-invariant and right $K$-invariant. Suppose the image of the
set of $g$ with $f(g^{-1}pg)\ne0$ lies in a compact subset of
$H\backslash G$. For every $g$ require integrability on $A\backslash M$
of
$$
  m\longmapsto f((j(m)g)^{-1}p(j(m)g))\,\omega(j(m)).
$$
Then `LeviFiberIntegrabilityStatement` asserts strong measurability and
integrability on $Z\backslash G$ of
$f(g^{-1}pg)\omega(g)v(g)$. Right invariance under the open level gives
local constancy on the quotient. In the finite sum of
`OuterQuotientStatement` the fiber above $Hg$ differs from the displayed
function by the constant $\omega(g)v(g)$.

## The intermediate integrals

`ShiftedUnitIntegrabilityStatement` uses topological twisted spaces for
$M$ and $G$ and a map $\iota$ intertwining their left and right actions
via $j$. Fix a point $y$ in the Levi space. Assume the orbital integral
at $y$ with the restricted character converges absolutely for every
Schwartz–Bruhat test, using the given quotient by $A$. For shifts $h$
near one in general position, require the moving point to be
$\iota(z(h)y)$ for $z(h)$ central in $M$, with a compact bound as above
for the twisted unit at that point. The bound may depend on $h$.

For fixed $g,h$, the test on the Levi is
$$
   x\longmapsto 1_{\widetilde K}(g^{-1}\iota(z(h)x)g).
$$
Indeed $z(h)$ commutes with $M$. In left torsor charts $\iota$ is the
closed embedding given by $j$ followed by inclusion of $H$. Translation
and conjugation are homeomorphisms. The pullback of the compact open
twisted unit is thus compact open, giving a Schwartz–Bruhat test. The
normalization condition on the twisted unit gives conjugation invariance
under its level. Assuming the indicated left and right invariance of each
projected weight, the conclusion is `UnitDeformation.IntegrableAt` near
one in general position. No uniform bound on the resulting integrals is
asserted.
