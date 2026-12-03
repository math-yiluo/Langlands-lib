# Length-additive composition of genuine intertwining integrals

Fix a nonarchimedean local field \(F\), a natural number \(n\) nonzero in \(F\),
a rank \(r\), a central cocycle \(\sigma\) on \(\mathrm{GL}_r(F)\) with
coefficients in \(\mu_n(F)\), and a local splitting \(D\) of the cover
projection. Use a faithful coefficient character \(\epsilon\) and a
continuous genuine inducing character on a maximal abelian subgroup of the
covered torus, bundled as \(P\) in `KPPrincipalSeriesWeyl`.

## Product of Weyl transports and measure scale

Let \(g_i\) lift the permutation matrix of \(w_i\) for \(i=1,2\). The
theorem `KPPrincipalSeriesCharacter.weylTwist_mul` identifies the result of
transporting \(P\) by \(g_2\) and then \(g_1\) with transport by \(g_1g_2\).
It uses the equality
\(g_2^{-1}(g_1^{-1}xg_1)g_2=(g_1g_2)^{-1}x(g_1g_2)\) for both the inverse
image of the inducing subgroup and the character on it.

For a lift \(g\) of \(w\), the integral subgroup of the lifted inversion
subgroup consists of elements whose projection lies in
\(\mathrm{GL}_r(\mathcal O_F)\). Let \(\mu_F\) be an additive Haar measure
on \(F\) for its Borel structure and put \(m=\mu_F(\mathcal O_F)\).
`IsKPIntertwiningHaarMeasure` requires a Haar measure of mass \(m^{\ell(w)}\)
on this integral subgroup. The length is `permutationInversionCount`, the
number of positive roots made negative by \(w\). This is the scale obtained
by the source's integration in additive root coordinates, with each
integral root subgroup having mass \(m\).

The integral subgroup is open by continuity of the projection. It is
compact because the split upper radical is the image of the continuous
radical section. The preimage of the integral group on the ordinary upper
radical is compact, and intersecting its lifted image with the closed
inversion subgroup gives the subgroup in question. The theorem
`exists_kpIntertwiningNormalizedHaarMeasure` takes Haar measure of mass one
on that compact open subgroup and multiplies by \(m^{\ell(w)}\). The number
\(m\) is finite and positive because \(\mathcal O_F\) is compact and open.

## Composition assertion

`KPIntertwiningCompositionStatement` assumes
\(\ell(w_1w_2)=\ell(w_1)+\ell(w_2)\). For the three lifts \(g_1,g_2,g_1g_2\),
take Haar measures with the scales above for the same \(\mu_F\). Let
\(I_2\) realize the absolutely convergent standard integral from the series
of \(P\) to that of its \(w_2\)-twist. Let \(I_1\) realize the absolutely
convergent integral on that target for \(w_1\).

The assertion is that \(I_1\circ I_2\), using the proved identification of
its target with the series of the product twist, realizes the standard
integral for \(g_1g_2\). `HasKPIntertwiningIntegral` includes absolute
integrability of the product integral at every vector and evaluation point.
The substitution in the iterated integral takes \((a_1,a_2)\) to
\((g_1a_2g_1^{-1})a_1\) in the product inversion subgroup. The source
uses length additivity and the compatible root measures for this
substitution and Fubini's theorem.

## Kazhdan–Patterson instance

For the source cover, choose a primitive \(n\)-th root witness, the Hilbert
pairing \(H\) in the chosen convention, and the special-linear pushout
with inverse Steinberg symbol \(H^{-1}\). Use `kpPullbackCocycle` with the
determinant correction and parameter \(c\), or the equivalent normalized
representative `steinbergKPCocycle`, and the topology of an open local
splitting. The statement also gives the composition with product lifts for
other central cocycles admitting the indicated locally split topology.
The source's permutation-lift convention in §I.1 realizes the product lift
as the chosen representative of \(w_1w_2\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §0.1, pp. 38–43 (PDF pp. 5–10), for the extension and local
splitting, §I.1, p. 58 (PDF p. 25), for the permutation lifts, and
Proposition I.2.3(a), pp. 62–63 (PDF pp. 29–30), for the length-additive
composition and the use of Fubini. Proposition I.2.4 and its proof on
pp. 63–65 (PDF pp. 30–32) use the additive measure scale \(m\).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
