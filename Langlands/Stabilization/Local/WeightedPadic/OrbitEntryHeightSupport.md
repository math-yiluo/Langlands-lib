# Valuation support of individual compact-picture entries

`OrbitEntryHeightSupport` states a uniform support inclusion for the
entries of `OrbitMatrixData.matrix`. It applies over any nonarchimedean
local field and needs no admissibility hypothesis on the twisting
character. Let $p$ denote projection to the discrete rational valuation
image, written multiplicatively. Given compact tests $h,f$, there is a
finite set $E$ contained in
$$
 \{p(x)p(y)^{-1}:h(x)\ne0,\ f(y)\ne0\}
$$
such that every entry at a class with representative $g$ vanishes
unless $p(g^{-1}\alpha(g))\in E$. The set is chosen before the ordinary
Fourier data, semistandard component, compact bases and matrix indices.
This implies `OrbitMatrix.FiniteHeights` for every such matrix.

This internal strengthening of the support argument in `OrbitHeightSupportProof`
uses the compact coordinates of `OrbitMatrixRealization`. The order of
$h,f$ agrees with the second and first tests respectively in J.-L. Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`),
§§3.1–3.3, pp. 48–50. The source uses a decay estimate along the moving
center in §3.2. The finite support statement here concerns the compact
picture before the sum in the matrix expansion.

The reason to expect this stronger assertion is that the bases stay
fixed when translating the torus by the restriction of an ambient unitary
unramified character $\chi$. For tests supported over single heights $a,b$,
the two slots, after conjugation of the second, should contribute
$\chi(a)^{-1}\chi(b)$, with $\chi$ viewed on the valuation image. The
kernel contributes $\chi(p(g^{-1}\alpha(g)))$. Integration over a
translation-invariant measure then forces equality of the heights by
separation by characters. The compact test supports meet only finitely
many heights. The assertion requires this argument at the level of each
entry, since summation could cancel nonzero values.
