# Coverage by normalized twisted orbital integrals

`Unramified.orbitValues` proves `OrbitValuesStatement`. The key point is to
show that the descended distribution detects the orbit itself, even if
its closure contains other orbits.

## A neighborhood on the orbit

Write $G=P.G$, $X=P.X$ and $Z_x=\overline{Gx}$. Invariance of $\pi$ and
closedness of the fiber over $\pi(x)$ put $Z_x$ in that fiber. Thus $Z_x$
is closed, invariant and a union of finitely many orbits.
`FiniteOrbitVanishingProof.exists_relOpen_orbit_of_finite_image` gives
an orbit $Gy=V\cap Z_x$ with $V$ open in $X$. Since $y\in Z_x$, the
open set $V$ meets $Gx$. The two orbits coincide. In particular $Gx$ is
locally closed and hence locally compact.

The orbit map $G\to Gx$ is open by `isOpenMap_smul_of_sigmaCompact`.
The kernel of the locally constant character $\omega$ is open, so its
image is $U\cap Gx$ for an open neighborhood $U$ of $x$ in $X$. If
$gx\in U$, write $gx=kx$ with $\omega(k)=1$. Then $k^{-1}g$ stabilizes
$x$, and the stabilizer hypothesis gives $\omega(g)=1$.

## Descent and support

For `OrbitMeasure` write $e:M\to G$ for the group isomorphism, $Z$ for
the subgroup fixing $x$ through $e$, $\nu$ for the quotient measure and
$b\ne 0$ for the scale. The formula on tests is
$$
 T(f)=b\int_{Z\backslash M} f(e(m)^{-1}x)\,\omega(e(m))\,d\nu(Zm).
$$
`Descends` supplies integrability for every test, so linearity of the
integral makes $T$ complex linear. It also gives
$\ker(P.\mathrm{test})\subseteq\ker T$. `LinearMap.liftOfSurjective`
produces a functional $\tau$ on the quotient with
$\tau\circ P.\mathrm{test}=T$. Surjectivity gives uniqueness. If $f$
vanishes on $Z_x$, the integrand vanishes everywhere, proving the
`Distribution.supportedOn` assertion.

Suppose $x$ lies outside the support of this pullback. Take a compact
clopen neighborhood $C$ of $x$ inside $U$ and disjoint from that closed
support. The map $a(Zm)=e(m)^{-1}x$ is well defined because $Z$ fixes
$x$. Lean checks the formula on each representative and deduces continuity
by the quotient topology. Thus $S=a^{-1}(C)$ is open and contains the
identity coset. On $S$, the neighborhood property applied to $e(m)^{-1}$
gives $\omega(e(m))=1$. The integrand for $1_C$ is exactly $1_S$.
Positivity on open sets gives $\nu(S)>0$, and integrability of this
indicator gives $\nu(S)<\infty$. Consequently $T(1_C)=b\nu(S)\ne0$,
contradicting `Distribution.mem_supportedOn_support` since $1_C$ vanishes
on the support.

## From values to the two spans

A positive rational viewed in $\mathbb C$ can have norm one only if it
is one. Thus for unitary $\omega$, `PositiveStabilizer` gives the full
stabilizer hypothesis. `HasValues` provides an integral at each such
point, and the preceding proof gives `CoversFiber` for the specified
set of functionals. Applying the all-fibers part of `OrbitalSpanningStatement`
to `WeightedDescent.generators` gives membership in `WeightedDescent.space`
for every functional supported on finitely many orbits.

For the single-fiber application, `LeviSlices.hasValues_of_pointFormulas`
uses $D.M$ as $M$, `D.groupEquiv.symm` as $e$ and `H.Z.subgroupOf D.M`
as $Z$. The inverse of a centralizing element still centralizes the image
of $x$. The conjugation formula and injectivity of `D.incl` therefore
show that $Z$ fixes $x$. The measure is `H.νM`, positive on nonempty
opens by compatibility, and the scale is the nonzero Levi discriminant
factor of $\alpha$. Restriction of the character identifies the integrand
with `D.leviOrbit` on precisely this quotient. The assumed convergence
and kernel vanishing give `Descends`. Any representing functional now
satisfies the Levi formula, so `PointFormulas` supplies the ambient
weighted formula for the same functional. Keeping both actions
$\alpha,\beta$, the determinant equation and the same measures gives
`D.Orbital`. The single-fiber part of `OrbitalSpanningStatement` then
puts the local geometric dual in the span of these functionals.

## Source and scope

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), I.5.1, pp. 119–120, describe the nonarchimedean geometric
dual and its orbital generators. II.2.1, pp. 259–260, selects orbits with
trivial character on the full centralizer. II.1.2, pp. 185–186, uses the
left quotient, right conjugation and the character evaluated on the
conjugating element in the equisingular weighted formula. II.2.3, p. 263,
uses geometric distributions with equisingular support for the weighted
germs. The argument here derives a sufficient criterion from the abstract
presentation in `OrbitalSpace`. It assumes the point formulas in the
Levi application and proves neither properness of the incidence projection
nor a germ expansion.

The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
