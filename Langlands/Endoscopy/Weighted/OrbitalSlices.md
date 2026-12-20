# Equisingular orbital integrals in stages

`OrbitalSlicesStatement` reduces `LeviSlices.AtClass` to ordinary orbital
integrals, a relative determinant and a local properness condition. The
motivation is the equisingular case in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2,
pp. 185–186, used for the diagonal term in II.4.5, pp. 304–305.
The formulation in terms of a proper projection and the separation of
the two linear actions are derived criteria.

## Discriminant and measures

For a linear automorphism $a$, put $d(a)=\det(1-a\mid L/\ker(1-a))$ and
$D(a)=|d(a)|_F^{1/2}$ with the residue-normalized absolute value.
The first assertion gives
$$
 d(a\oplus b)=d(a)\det(1-b) \qquad (\det(1-b)\ne0).
$$
Indeed the full kernel is $\ker(1-a)\times 0$. This is the block
calculation of `LeviDiscriminant.detModuloKernel_prodMap`.
The two blocks model the action of the semisimple part on the Levi
Lie algebra and the transverse directions.

Write $Z\le M\le G$ for the centralizing subgroup, Levi and ambient group.
`OrbitMeasures` uses the same Haar measure on $Z$ in both groups via
the canonical equivalence with its copy inside $M$. The three measures on
$Z\backslash G$, $Z\backslash M$ and $M\backslash G$ satisfy the
quotient integral formulas for these choices. In the intended application
$Z$ consists of points of the connected centralizer of the orbit point
$x$. The hypotheses only require that it be a closed subgroup fixing
$\iota(x)$ on which $\omega$ is trivial.

## The two integrals

`LeviSlices.Orbital` requires a point $x$ above the class $y$, the
measures above and the following formulas for the same $\tau$ and $R$.
Here $v$ is the specified twisted weight, $u$ is the indicator of the
hyperspecial coset, and $[f]$ denotes the image of a Levi test.
$$
 \tau([f])=D(a)\int_{Z\backslash M} f(m^{-1}\cdot x)\omega(m)\,d\dot m,
 \qquad
 R.r(\tau)=D(a\oplus b)\int_{Z\backslash G}
 u(g^{-1}\iota(x)g)\omega(g)v(g)\,d\dot g.
$$
Both integrands must be integrable and the second strongly measurable.
The function $\Delta(y)$ equals $\det(1-b)$. The second assertion,
`OrbitGeneratorStatement`, assumes $\Delta(y)\ne0$ and the slice ratio
$|\Delta(y)|_F^{1/2}$. It places $\tau$ in the local geometric dual and
gives integrability and the weighted formula of `LeviSlices.generators`.
The support follows from the first integral since the class is invariant.
In the integral over $Z\backslash M$ at $g$, left $M$-invariance
of $v$ leaves the test $f_g(x')=u(g^{-1}\iota(x')g)$. Integration
in stages thus uses the first formula multiplied by $\omega(g)v(g)$.
Factoring the discriminant avoids dividing by $D(a)$.

## Nearby classes

`OrbitAtClassStatement` uses `OrbitData` at $c$. Assume the ambient
group is Hausdorff and locally compact, $M$ is closed and the two measures
on $M$ and $M\backslash G$ are s-finite. Over some neighborhood of $c$
require properness of the projection to the class from pairs $(y,Mg)$
for which some $x$ over $y$ satisfies $f_g(x)=1$. A compact neighborhood
then bounds the contributing cosets in a compact set. Openness of the
quotient map allows a compact set of representatives in $G$ in the sense
that it meets each of these cosets.

Assume also that $\Delta$ is continuous at $c$ and nonzero there, the
ratio formula holds nearby and the indicated orbital distributions span
the nearby local duals. The absolute value is locally constant away from
zero, so the ratio is constant near $c$. Together these conclusions give
`AtClass`. The criterion leaves properness, generation, the two orbital
formulas and the geometric interpretation of the linear actions as inputs.
