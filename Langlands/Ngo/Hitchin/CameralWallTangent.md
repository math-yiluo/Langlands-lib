# One supplementary direction on a reflection wall

`Langlands.Ngo.Hitchin.Wall.wall_supplement` is the differential calculation
used here for the transversality argument of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §4.7. Write $S$ for the coordinate algebra of the split
toral space, $R=S^W$ for the invariant ring, and $p:R\to S$ for the inclusion.
For each root $\alpha$ there is a function $d$ with $\alpha\nmid d$ such that
at every rational point $x$ of $V(\alpha)\cap D(d)$ one direction suffices to
supplement the tangent image of the quotient.

The exact condition `Supplement p x t` uses maps to the dual numbers. The map
$t$ is a tangent at $x\circ p$. For every tangent $z$ there, some scalar $c$
and tangent $w$ at $x$ satisfy

$$
(w(p(r)))_1=z(r)_1+c\,t(r)_1\qquad(r\in R),
$$

where the subscript denotes the infinitesimal coefficient. This includes the
case of surjective differential.

## Inertia and tangent detection

`ToralWeyl.inertia` identifies the elements acting trivially modulo $\alpha$
as $1$ and the reflection $s_\alpha$. For every other element $g$ choose a
function $u_g$ with $\alpha\nmid g u_g-u_g$. Their product of differences
is the required $d$, using factors $1$ for the two inertia elements. The
root is prime, so the product remains nonzero modulo the root. At points of
the indicated open the stabilizer is exactly the inertia group.

For a tangent killed on invariants, let $D$ denote its infinitesimal
coefficient. The sum of $D(g u)$ over the Weyl group vanishes since the orbit
sum is invariant. `GradientInterpolation.interpolate` applied at the kernel
of $x$ shows that $D$ kills functions fixed by $s_\alpha$. The multiplier in
the interpolation identity has nonzero value at $x$. For a linear function
$y$ coming from a lattice element, $y+s_\alpha y$ is fixed and differs from
$2y$ by an integral multiple of $\alpha$. If $D(\alpha)=0$, then $2D(y)=0$.
The order condition makes two invertible in the presence of this reflection.
The lattice generators therefore detect that the entire tangent vanishes.

## Passing from the kernel to the image

`toralCoordinates` and `toralPolynomiality` give polynomial coordinates of
the same finite cardinality on both sides. `coordJet` assigns dual-number
values to the variables. Polynomial induction proves linear dependence of
the infinitesimal coefficient on the chosen direction. The calculation above
embeds the kernel of the differential into the ground field by $D\mapsto
D(\alpha)$. Rank-nullity bounds the cokernel dimension by one as well.
`exists_supplement` lifts a generator of the cokernel, using zero for a zero
cokernel, and extends the resulting coordinate identity to all polynomials.
