# Geometric distributions paired through real matching

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1, pp. 491–492, define the transferred generators of
$D_{\mathrm{tr\text{-}orb}}$ using the image of the stable part of a
space upstairs. In (8), pp. 496–497, they use the behavior of transfer
under multiplication by affine characters. `RealMatchingImageStatement`
isolates the linear algebra and support calculation for one system of
matching equations and the characters `IsGeometricMultiplier`.

Write $A,B$ for the invariant quotients of compact smooth tests on the
source and the auxiliary group $J$. Use the quotient measures of $D$
and $S$ respectively, with trivial orbital character on $J$.
`Transfer.Archimedean.OrbitalStatement` is the explicit Endoscopy
premise for these quotients. In `Matches` the raw stable orbital sum and
the raw weighted source sum use the full centralizers and the coefficients
$b$ on matching pairs, extended by zero off the matching locus.

`RealDualMatches` asks that for every matching pair $(f,g)$,
$$
\xi([f]_A)=\delta([u]_B)
$$
whenever $u$ is compact smooth and agrees with $g$ near every point of
a finite union of rational twisted orbits supporting $\delta$.
Only the use of this predicate on geometric $\delta$ is intended here.
The germ rule preserves derivatives transverse to the orbits.

For a subspace $M$ of the continuous dual of $B$, `realMatchingImage`
is the span of geometric $\xi$ paired in this way with some geometric
$\delta\in M$ annihilating the common kernel of the regular stable sums.
The statement says that every element of this span already has a single
such witness. If $M$ is invariant under all geometric character
multipliers, so is the image. `GeometricMultiplierInvariant` uses the
transpose convention $(\chi\xi)([f])=\xi([\chi f])$. The motivation for
invariance is the matching of $\chi f$ with $c\psi g$ in
`CharacterMatchingStatement`, with the scalar $c$ absorbed in the
auxiliary distribution.

With the additional Endoscopy premise
`Transfer.Archimedean.CentralAverageStatement`, the germ rule for
geometric $\delta$ is equivalent to the following integral rule for
all matching pairs and all compact smooth $u$ with the displayed average.
In the convention of II.1.10 (4)–(5), pp. 214–215, let $i$ be the
central inclusion, $dc$ any Haar measure, and $\lambda_\natural=S.\chi$.
Then
$$
g(y)=\int\lambda_\natural(c)u(i(c)y)\,dc
\quad\Longrightarrow\quad
\xi([f]_A)=\int\lambda_\natural(c)\delta([u(i(c)\,\cdot)]_B)\,dc,
$$
with integrability on the right. The auxiliary test transforms by
$\lambda_\natural^{-1}$. This equivalence comes from the two descriptions
of the projection in `AuxiliaryGeometricProjectionStatement`.

The coefficients are arbitrary. These assertions neither identify them
as transfer factors nor guarantee existence of a matching test for each
$f$. Without such existence the equations can leave $\xi$ undetermined.
Identifying this image with an image under endoscopic transfer requires
the corresponding transfer theorem.
