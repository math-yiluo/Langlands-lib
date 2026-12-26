# Rational twisted heights and their dual tori

The height of a point in a twisted space belongs to an affine lattice.
The projection to an ambient twisted space needs the image of the
chosen Levi origin. This is the coordinate calculation for the heights
in Mœglin–Waldspurger, volume 1, II.1.6, pp. 197–198, and for the
projection in Waldspurger, *La formule des traces locale tordue*,
§6.4 (6) and (10). It combines the constructions in `AffineHeight`,
`SourceHeight`, `Weighted.TwistedHeight`, `Weighted.LeviHeight` and
`SpectralMeasure`.

## Realized heights

Work over a characteristic zero nonarchimedean local field $F$ in
`Type`. Take rational twisted source spaces $X,M$ and a `SourceLevi X M`.
The source structures include connected reductivity, the automorphisms,
characters, measures and convergence for the normalized regular orbital
integrals. The Levi data include an embedding $i$ of the groups on
rational points, the map $j(m)=i(m)z$ between origin charts and the
restriction of characters and measures.

`HasLatticeCoordinates` compares two descriptions for each source.
In `heightLattice` of `AffineHeight`, the logarithm is a homomorphism
on the group of invariant rational characters. In `Weighted.HeightImage`
the same values form a function on the subtype of fixed characters.
The invariant subgroup is the kernel of restriction minus the identity.
Identifying these two index types and forgetting the homomorphism
structure on the values gives an additive equivalence on the images.
It is uniquely determined by matching the two heights of every rational
point, since the height map onto its image is surjective. In the chart
of `rationalTwist`, the coordinate relative to $\delta$ is the height of
$m\delta^{-1}$, hence the difference of the heights of $m$ and $\delta$.

The last part of `HasLatticeCoordinates` uses `Weighted.HeightLatticeLaws`.
For $n$ the integral rank of the realized height group, the integer span
of the standard basis of $\mathbb R^n$ is a full lattice and there is
an additive equivalence of the height group with it. This lattice is
`Weighted.heightLattice n`. The notation `heightLattice M.α` without
`Weighted` refers to the image in character homomorphisms.

## Levi projection

`RationalHeightsStatement` asserts `HasLatticeCoordinates` for both
sources. Its other assertions work with **any** additive equivalences
$e,g$ of the Levi and ambient height images with full lattices
$\Lambda,\Gamma$, respectively. Write $D,C$ for their original
`Weighted.twistedHeight` charts and put $c=g(C(z))$.

The affine map `projectHeight` applies `Weighted.leviHeight` after
$e^{-1}$ and returns a height in the original ambient coordinates.
The additive map $p=$ `projectLinear` uses the linear part and applies
$g$ to its result. The statement gives
$$
 g(\mathrm{projectHeight}(x))=p(x)+c,\qquad
 \mathrm{projectHeight}(e(D(m)))=C(j(m)).
$$
`basedAmbient` is the translated chart $C'(u)=g(C(u))-c$. Consequently
$C'(j(m))=p(e(D(m)))$. `latticeOrbits` retains the normalized regular
orbital forms of `Weighted.sourceChart M` and reindexes their heights
as $e(D(m))$ at each regular $m$.

For any complex multiplier $b$ of the original ambient height, put
$b'(y)=b(g^{-1}(y+c))$. The two compact cutoff operators satisfy
$$
 C'.\mathrm{compactCut}(b')=C.\mathrm{compactCut}(b),\qquad
 b'(p(x))=b(\mathrm{projectHeight}(x)).
$$
This allows the linear support formula in `HeightSupport` to be used
with the original affine heights.

## Dual parameters

The last two conclusions give a unique additive homomorphism
$\iota$ from the ambient imaginary torus to the Levi imaginary torus
with $e_x(\iota\nu)=e_{p(x)}(\nu)$, and a unique probability additive
Haar measure on the Levi torus. Here $e_x$ is `Spectral.phase`.
The homomorphism can be obtained by extending $p$ real-linearly from
a lattice basis and pulling back linear forms. This carries periods
to periods, and equality of all the phases means equality modulo the
$2\pi$ periods. The Haar assertion is the one in `SpectralMeasureStatement`.
The file states these results and defines the height and orbital maps.
