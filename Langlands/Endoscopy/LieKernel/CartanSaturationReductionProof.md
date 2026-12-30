# Bounding a normalized orbital integral by a saturation volume

`cartanSaturationReduction` proves the
[implication](CartanSaturationReduction.md) assuming the
[volume estimate](CartanSaturation.md). The argument uses the Weyl
measure formula on one Cartan. It gives one constant for all the
regular parameters with the specified rational stabilizer.

Fix a regular $x$. Write $T=\ker(\operatorname{ad}x)$, let $Q$ be the
left quotient by the rational stabilizer of $x$, and write
$p(v,[g])=\operatorname{Ad}(g^{-1})v$ for `WeylFibres.orb hx`.
Use the kernel's measures $m$ on $T$, $\nu$ on $Q$ and $\mu$ on the
ambient Lie algebra. Coherence supplies a normalization $N$ by
`RegularProof.regular`. Set $r=N.b(x)/N.a>0$ and let $n$ be the
rational Weyl order of $x$.

## Comparing measures on a rectangle

Let $K$ be compact and open in the ambient space. Suppose
$v\in T$ has adjoint kernel $T$, and $S\subset Q$ is compact with
$p(\{v\}\times S)\subset K$. Write $\delta$ for the positive
half-discriminant of $v$. In `CartanSaturation.patch`, continuity
of $p$ and compactness of $S$ give a neighbourhood of $v$ on which
$p(b,q)\in K$ for every $q\in S$. The generic locus in $T$ is open
and the half-discriminant is locally constant there. Intersecting
with a compact neighbourhood and taking an open neighbourhood inside
the intersection gives $B$ with $0<m(B)<\infty$ on which the adjoint
kernel and half-discriminant stay fixed.

The adjoint action fixes the Lie centre pointwise. Indeed, the
centralizer of a central Lie element is a closed subgroup with the
whole Lie algebra. It is smooth by Cartier's theorem in characteristic
zero. Connectedness and `lieSubgroupEquality` then give the whole
group. This proves `CartanSaturation.fixes_center`, so the image of
$B\times S$ lies in $E=K\cap\operatorname{Sat}(B)$ for the saturation
by centre-fixing automorphisms.

In `WeylConcrete.map_orbit_cartan`, the product measure whose
pushforward is $n$ times a restriction of $\mu$ has density
$r\delta^2$ relative to $m\times\nu$ on this rectangle. Since $T$
is abelian and the Lie algebra has central radical, the assumed
estimate applies. Thus

$$
r\delta^2 m(B)\nu(S)\ \leq\ n\mu(E)
\ \leq\ nC\delta m(B).
$$

The first inequality uses `Measure.le_map_apply`, so it needs no
measurability assertion about $E$. The right side is finite.
`CartanSaturation.rectangle` passes to real values and cancels
positive factors. Consequently `CartanSaturation.fibre_bound` gives
$\delta\nu(S)\leq nC/r$, with $C$ independent of $v$, $S$ and $B$.

## The prescribed quotient measure

In `CartanSaturation.test_bound`, take $K=\{f\ne0\}$, compact and
open by local constancy and compact support. A regular $y$ with the
same rational stabilizer as $x$ has the same Cartan by
`WeylCartanFacts.cartan_eq_iff_torus_eq`. Regard $y$ as $v\in T$.
The set $S=p(v,\cdot)^{-1}(K)$ is compact because the orbit of $y$
is closed and the orbit map is a closed embedding after identifying
the two quotients. `Kernel.measures_congr_ν` transports the measure of
$x$ to that of $y$ under this identification. Thus the integral in
$J(y,f)$ is exactly the integral of $f(p(v,q))$ against $\nu$. If
$|f|\leq M$, then

$$
|J(y,f)|\leq M\delta\nu(S)\leq MnC/r.
$$

This bound permits the entire ambient space as a neighbourhood of
each $H\in T$, including every singular $H$.
