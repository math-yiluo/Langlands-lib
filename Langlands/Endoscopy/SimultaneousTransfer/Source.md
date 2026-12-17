# Normalized source orbital forms on rational points

## Regular points

For a group scheme $G$ over $F$, choose a rational point of the twisted
space as origin. Write $p$ for the point with coordinate $p\in G(F)$ and
$\theta$ for the automorphism at the origin, as in
[AlgebraicOrbit](AlgebraicOrbit.md). `TwistedSemisimple` asks for a Borel
pair over $\bar F$ preserved by $\operatorname{Int}(p)\circ\theta$.
Preservation is expressed by automorphisms of the two subgroups commuting
with their inclusions and this action. `SemisimpleModel` adds
a smooth affine representative $Z$ of its fixed subgroup.
`RegularModel` requires this representative to be commutative with
$Z^\circ$ a torus. In particular, the full centralizer need not be connected.
`Regular` is the subtype of points admitting such a model, so multiple
presentations do not add indices.

This follows Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.1.3 p. 5, I.1.5 p. 8, I.2.4 pp. 34–35 and I.4.12
pp. 97–98 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
We use the semisimple strongly regular locus of I.1.3 and the elliptic
argument of I.4.12 for the source indices. This reads the phrase
“très régulier” in the quotient definition on p. 34 in that sense.
No comparison with a quotient taken on a smaller dense set is asserted.
`FiniteGeometricOuterOrder` implements the finite outer action condition
by requiring a positive power of the geometric automorphism to be inner.

## Measures and tests

`PointInstances` installs the rational point topology on affine groups
and its Borel structure in a scope, using the rational point results in
[PointTopology](../../AlgebraicGeometry/PointTopology/RationalPointHaarProof.md).
`Source` uses a connected reductive group over a nonarchimedean local
field, a character $\omega$ continuous as a complex function and a Haar
measure $dg$. At each regular $p$ choose a model, the inclusion of
$H=Z^\circ(F)$ in the stabilizer $C$ and measures as in
[Centralizer](Centralizer.md), compatible for counting measure on
$H\backslash C$. The inclusion is one conclusion of
`SchemeCentralizerStatement`. No existence or coherence under transport
of these choices is claimed here.

`SemisimpleOrbitProperStatement` is a geometric input in characteristic zero.
For any semisimple model, it asserts that $Hx\mapsto x^{-1}p\theta(x)$ is proper. This also covers the projection of an auxiliary regular point
without imposing strong regularity on the projection. The reason to
expect this is the closed geometric semisimple orbit, local sections of
the smooth orbit map on local points, and the finite cover from replacing
$C$ by $H$. In particular, closedness of the rational orbit inside the
geometric orbit requires an argument about local points. This module does
not prove that input. `Source.convergence` applies it and
[`WeightedIntegrableStatement`](OrbitRestriction.md) to obtain absolute
convergence with the chosen measures.

Given convergence, `Source.normalized` and `Source.tests` give the linear
forms on the Schwartz–Bruhat space of $G(F)$ in the chosen Haar frame.
For $\omega|_H=1$ their values are

$$
  D^{\widetilde G}(p)^{1/2}
  \int_{H\backslash G(F)} \omega(x) f(x^{-1}p\theta(x))\,d\dot x.
$$

Otherwise the form is zero. The scalar uses `sqrtDiscriminant` with the
residue-normalized absolute value. `Tests.Q` on these tests takes the
quotient by the common kernel of these forms. The construction uses the
neutral measure throughout, leaving the rational component index for the
matching coefficients of I.2.4. The endoscopic origin of the character
and the comparison with transfer factors are separate issues.
