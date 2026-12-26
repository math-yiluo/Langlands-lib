# Compact reduction for twisted Levi orbits

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.9(1)–(2), pp. 954–955, the support argument reduces
compactness for the recursive weighted integral to compactness for its
initial term. `TwistedReductionStatement` gives the geometric reduction
and applies it on the common regular locus over a nonarchimedean local
field of characteristic zero.

For the embedding $j$ of a twisted Levi, `CompactReduction` says that
for every compact set $K$ in the ambient space there is a compact set
$\Omega$ in the Levi with
$$
  j^{-1}(K^{G(F)})\subseteq \Omega^{M(F)}.
$$
The superscripts mean saturation by twisted conjugation. This inclusion
suffices for the vanishing argument. It is asserted for every source
Levi and for the downstairs embedding of every auxiliary target Levi,
with the Iwasawa measure identity in the restriction data.

For common regular $p$, the initial row is
[`Geometry.raw`](TwistedRows.md), the
[equisingular integral](../../TraceFormula/Local/Equisingular.md)
of vol. 1, II.1.2, pp. 185–186. It uses the square root of the absolute
discriminant, the character-weighted restriction on the neutral quotient,
and the hull volume for the supplied projected logarithmic heights.
For each compact test it vanishes outside the conjugates of a compact
set of Levi points.

Take a finite partially ordered system of source spaces with this Levi
and with a common regular locus contained in the regular locus at every
level. Suppose the compact maps and rows satisfy
$$
 {}^c I_g(p,[f])=J_g(p,f)-
   \sum_{l<g}{}^c I_l(p,{}^c\phi_l^g(f)).
$$
The same compact support property holds for every level and every
ordinary test class. This last conclusion concerns the regular point
rows of a supplied recursion. Compact reduction itself applies to all
Levi points, without regularity.
