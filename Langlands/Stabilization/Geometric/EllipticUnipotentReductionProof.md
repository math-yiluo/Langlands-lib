# Proof of the reduction of the elliptic forms

This file proves the statements of
`Langlands.Stabilization.Geometric.EllipticUnipotentReduction`, Lemma 2.1
of James Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), pp. 16–18. The proof follows Arthur's:
it expands the elliptic forms over the extended elliptic sets, removes the
terms that are not central translates and reindexes the rest by pairs
\((z,\alpha)\).

## Auxiliary lemmas

- `finsum_mem_eq_finsum_finsum_mem` reindexes a `finsum` over a set \(E\) by
  pairs: given \(t : Y\to U\to X\), injective on \(Y\times W\), with values in
  \(E\), and a summand \(\Phi\) that vanishes on the points of \(E\) outside
  the image and has finitely many nonzero values on \(E\),
  \(\sum_{x\in E}\Phi(x)=\sum_y\sum_{a\in W}\Phi(t\,y\,a)\). The proof
  restricts the sum to the image, transports it along the injective map
  (`finsum_mem_image`) and splits the sum over \(Y\times U\) with
  `finsum_curry`.
- `finsum_mem_sub_of_finite`: the sum of a difference over a set is the
  difference of the sums when both have finitely many nonzero terms there.

## Part (a): `endoscopicEllipticReduction`

The invariant form \(I_{\rm ell}(f,S)\) is a sum over
\(\Gamma_{\rm ell}(G,V,\zeta)\). By `CoefficientFamilies.extended_of_elliptic`
(module `Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelInduction`),
\(\Gamma_{\rm ell}(G,V,\zeta)\) is contained in `CV.ΓEell`, so it equals the sum
over `CV.ΓEell` of \(a^G_{\rm ell}(\gamma,S)f_G(\gamma)\), with
\(a^G_{\rm ell}\) set to zero off \(\Gamma_{\rm ell}(G,V,\zeta)\). So the
left-hand side is the sum over `CV.ΓEell` of
\[
\Phi(\gamma)=\bigl(a^{G,\mathcal E}_{\rm ell}(\gamma,S)-a^G_{\rm ell}(\gamma,S)\bigr)f_G(\gamma).
\]
The reindexing lemma, with \(t=\) `J.translate` and \(W=\) `CV.ΓEunip`,
applies: the translates are injective (`translate_injective`), they lie in
`CV.ΓEell` (hypothesis 1), \(\Phi\) has finitely many nonzero terms
(hypotheses 4 and 5), and \(\Phi\) vanishes at the elements that are not
central translates (hypothesis 2, Proposition 2.1(a) of STF II). For fixed
\(z\), hypothesis 3 (Corollary 2.2(a)) and `invariant_translate`, which gives
\(f_G(z\alpha)=(f_z)_G(\alpha)\), turn \(\Phi(z\alpha)\) into
\[
a^{G,\mathcal E}_{\rm unip}(\alpha,S)(f_z)_G(\alpha)-a^G_{\rm unip}(\alpha,S)(f_z)_G(\alpha).
\]
The sum over `CV.ΓEunip` of the second term is \(I_{\rm unip}(f_z,S)\),
since \(\Gamma_{\rm unip}(G,V,\zeta)\) is contained in `CV.ΓEunip`, again by
`CoefficientFamilies.extended_of_elliptic`. Hypotheses 6 and 7 split the sum into
\(I^{\mathcal E}_{z,\rm unip}(f,S)-I_{z,\rm unip}(f,S)\).

## Part (b): `stableEllipticReduction`

The form \(S^G_{\rm ell}(f,S)\) is the sum over `CV.ΔEell` of
\(b^G_{\rm ell}(\delta,S)f^{\mathcal E}_G(\delta)\). Because \(f\) lies in
`DV.stablyNull`, \(f^{\mathcal E}_G(\delta)=0\) for \(\delta\) in `DV.Δ`.
The reindexing lemma with \(t=\) `J.translateE` and \(W=\) `CV.ΔEunip`
applies by `translateE_injective`, hypothesis 2 and hypothesis 5. The summand
vanishes at the elements that are not central translates: on `DV.Δ` because
\(f\) is unstable, and off `DV.Δ` by hypothesis 3 (Proposition 2.1(b) of
STF II). For fixed \(z\) and \(\beta\): if \(z\beta\) lies in `DV.Δ`, both
\(f^{\mathcal E}_G(z\beta)\) and, by `endoscopic_translateE`,
\((f_z)^{\mathcal E}_G(\beta)\) vanish; otherwise hypothesis 4
(Corollary 2.2(b)) and `endoscopic_translateE` give
\(b^G_{\rm ell}(z\beta,S)f^{\mathcal E}_G(z\beta)=
b^G_{\rm unip}(\beta,S)(f_z)^{\mathcal E}_G(\beta)\). The inner sum is then
\(S^G_{z,\rm unip}(f,S)\).

`ellipticUnipotentReduction` is the pair of the two proofs.
