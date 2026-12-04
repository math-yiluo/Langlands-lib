# Inversion coordinates on the lifted intertwining subgroups

Let \(F\) be a nonarchimedean local field, \(n\) a natural number nonzero
in \(F\), \(\sigma\) a central cocycle on \(\mathrm{GL}_{m+1}(F)\) with
values in \(\mu_n(F)\), \(q\) the projection of its extension
\(\widetilde G\) onto \(\mathrm{GL}_{m+1}(F)\), and \(D\) a local
splitting giving \(\widetilde G\) its topology. For \(g\in\widetilde G\)
the standard intertwining integral of the module
`Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral` runs over
the subgroup `kpIntertwiningSubgroup σ D hn g`
\[
\widetilde U_g=\widetilde U\cap g\,\widetilde U^-g^{-1},
\]
where \(\widetilde U\) and \(\widetilde U^-\) are the lifted upper and
lower unipotent radicals of the singleton shape. Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.1 and §I.2)
integrate over the canonical lift of \(U\cap wU^-w^{-1}\) in additive
root coordinates. This module identifies \(\widetilde U_g\), when \(g\)
lifts the permutation matrix of \(w\), with that canonical lift. It
transports the inversion coordinates of the module
`Langlands.Group.GL.InversionUnipotentHaar` to it and shows that the
Haar measures of `IsKPIntertwiningHaarMeasure` (module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionStatement`)
are exactly the coordinate measures.

## The lifted intertwining subgroup

`singletons_oppositeUnipotentSubgroup_eq_lowerUnipotent`: the opposite
radical of the singleton block shape is the lower unipotent group.
`kpLowerSection` is the unique splitting of \(q\) over it
(`oppositeBlockUnipotentSplitting`, module
`Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic`), whose
range is the lifted opposite radical (`mem_kpOppositeRadical_iff`).

The key step is `inv_mul_kpUpperUnipotentLift_mul_mem`. Let
\(s\) be the canonical splitting `kpUpperUnipotentLift` over the upper
unipotent group, and let \(u\) be upper unipotent with \(q(g)^{-1}uq(g)\)
lower unipotent. Then \(g^{-1}s(u)g\) lies in the range of the lower
section. Proof: choose a lift \(\ell\) of the long Weyl element \(L\).
Conjugating \(s\) by \(L\) and by \(\ell^{-1}\) gives a splitting over the
lower unipotent group, which by uniqueness is the lower section. With
\(x=\ell g^{-1}\), the element \(q(x)uq(x)^{-1}=L(q(g)^{-1}uq(g))L^{-1}\)
is upper unipotent. The Library's conjugation rule
`conj_glUpperUnipotentSplitting` (module
`Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation`)
gives \(x\,s(u)\,x^{-1}=s(q(x)uq(x)^{-1})\), and conjugating back by
\(\ell^{-1}\) gives the claim.

Consequences:

- `kpWhittakerLift_val`, `kpUpperUnipotentLift_mem`,
  `kpUpperUnipotentLift_projection`: the lifted upper radical
  `kpWhittakerSubgroup` is the image of \(s\), and each of its elements
  is \(s\) of its projection;
- `mem_kpIntertwiningSubgroup_iff`: \(\widetilde U_g\) consists of the
  \(s(u)\) with \(u\) upper unipotent and \(q(g)^{-1}uq(g)\) lower
  unipotent;
- `permutation_conj_mem_lowerUnipotent_iff` and
  `projection_mem_inversionUnipotent`: when \(q(g)\) is the permutation
  matrix of \(w\), this condition says \(u\in U\cap wU^-w^{-1}\), so
  \(q\) maps \(\widetilde U_g\) into `inversionUnipotent F w`.

## Coordinates

`kpInversionLift σ hn w X` is \(s\) of the point of
\(U\cap wU^-w^{-1}\) with inversion coordinates \(X\)
(`projection_kpInversionLift`); it lies in \(\widetilde U_g\)
(`kpInversionLift_mem`) and depends continuously on \(X\)
(`continuous_kpInversionLift`). `kpInversionCoordinates D hn hg` is the
resulting homeomorphism \(\widetilde U_g\cong F^{\mathrm{Inv}(w)}\):
forward, the inversion coordinates of the projection; backward,
`kpInversionLift`.

`kpInversionLift_mul`: for a length-additive product \(w_1w_2\) and a
lift \(g_1\) of \(w_1\),
\[
g_1\,s(a_2)\,g_1^{-1}\,s(a_1)=s\bigl(w_1a_2w_1^{-1}a_1\bigr)
\]
for \(a_i\in U\cap w_iU^-w_i^{-1}\) given by coordinates, by
`conj_glUpperUnipotentSplitting` and multiplicativity of \(s\). This is
the cover form of the product map `inversionProduct`.

## The coordinate measure

For an additive Haar measure \(\mu_F\) on \(F\) (Borel structure),
`kpInversionMeasure D hn hg μF` is the image of
\(\bigotimes_{\mathrm{Inv}(w)}\mu_F\) under the inverse coordinates.

- `kpInversionMeasure_isMulLeftInvariant`: it is left invariant,
  because left translation by \(a\in\widetilde U_g\) corresponds in
  coordinates to left translation by \(q(a)\), which preserves the
  product measure (`inversionCoordinates_mul_measurePreserving`).
- `kpInversionCoordinates_symm_preimage_integral` and
  `kpInversionMeasure_integral`: the integral subgroup
  `kpIntegralIntertwiningSubgroup` (projection in
  \(\mathrm{GL}_{m+1}(\mathcal O_F)\)) corresponds to
  \(\mathcal O_F^{\mathrm{Inv}(w)}\), so it has mass
  \(\mu_F(\mathcal O_F)^{\ell(w)}\) (`card_isInversionRoot`).
- `eq_kpInversionMeasure`: a measure satisfying
  `IsKPIntertwiningHaarMeasure σ D hn μF w g` equals
  `kpInversionMeasure`. Both are left-invariant Radon measures on the
  second-countable locally compact group \(\widetilde U_g\), so they are
  proportional (Mathlib's `Measure.isMulLeftInvariant_eq_smul`); the
  masses of the integral subgroup agree and are finite and nonzero, so
  the factor is \(1\).
- `exists_eq_smul_kpInversionMeasure`: every Haar measure on
  \(\widetilde U_g\) is \(c\) times the coordinate measure with
  \(0<c<\infty\), using the normalized Haar measure of
  `exists_kpIntertwiningNormalizedHaarMeasure`.
- `integral_kpInversionMeasure`, `integrable_kpInversionMeasure_iff`,
  `lintegral_kpInversionMeasure`: Bochner integrals, integrability and
  lower Lebesgue integrals for the coordinate measure are the
  corresponding notions on \(F^{\mathrm{Inv}(w)}\) after composing with
  `kpInversionLift`.
