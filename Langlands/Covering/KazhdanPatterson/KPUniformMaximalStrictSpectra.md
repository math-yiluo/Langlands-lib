# Strict maximal Jacquet spectra from uniform central annihilators

This module reduces the strict maximal Jacquet spectral test
`HasStrictKPMaximalJacquetSpectra` for a subquotient of a uniform covered
cuspidal induction to central annihilators on its uniform Jacquet module. It is
the Jacquet-module part of Casselman's square-integrability criterion as used in
the argument of Lapid and Mínguez, Lemma A.3, to which Kaplan, Lapid and Zou,
§7.1, refer for Kazhdan–Patterson covers.

## Setting

Let `σ` be a cocycle of `GL_{md}` with a local splitting `D`, let `B` be the
uniform block shape with `m` blocks of size `d > 0`, and let `I` be its root set.
Let `τ` be a genuine quasicuspidal representation of the covered Levi of `B`, and
let `π` be a genuine subquotient of the normalized induction of `τ`.

## Statements

- `hasStrictAnnihilator_of_equiv`: a strict annihilator (a monic polynomial with
  all roots of norm below one that kills the operator) of one group element
  transfers along an isomorphism of representations.
- `kpLeviPrefixUniformizerPower_maximal_mem_kpStandardLevi`: the test element
  `kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape r i) 1` of a maximal cut lies in
  every covered standard Levi, because its projection is the diagonal matrix
  given by `projection_kpLeviPrefixUniformizerPower_maximal`.
- `kpMaximalCutTestElement σ i I`: this test element as an element of the
  covered standard Levi `M̃_I = kpStandardLevi σ I`; its underlying element of the
  cover is the test element itself (`coe_kpMaximalCutTestElement`).
- `hasStrictKPMaximalJacquetSpectra_of_uniformCentralAnnihilators`: assume that for every
  maximal cut `i` with `d ∣ i + 1`, every element `z` of the center of the uniform
  covered Levi `M̃_I` whose projection equals the projection of the test element
  of that cut has a strict annihilator on the uniform Jacquet module
  `(kpLeviJacquet σ D hn (I ⊆ univ)).obj (pullback π)`. Then `π` satisfies
  `HasStrictKPMaximalJacquetSpectra`.

## Proof

Fix a maximal cut `i`, with shape `C = kpMaximalJacquetShape (md) i`.

If `d` does not divide `i + 1`, then the first block of `C` has a size not
divisible by `d`. By `kpNormalizedJacquet_subquotient_subsingleton_of_not_dvd` the
normalized Jacquet module of `π` along `C` is zero, and
`hasStrictLocalSpectrum_of_subsingleton` gives the test.

If `d` divides `i + 1`, both blocks of `C` have sizes divisible by `d`, so
`kpUniformShape_roots_subset_of_dvd` gives `I ⊆ J`, where `J` is the root set of `C`.
The test element `g` of `C`, read in `M̃_I` as `kpMaximalCutTestElement`, is central in `M̃_J`: it is central in
the covered Levi of `C` by `kpLeviPrefixUniformizerPower_mem_center`, which is `M̃_J`.
Hence the element `z = g` of `M̃_I` is central in `M̃_I` and has the projection of `g`,
so the hypothesis gives a strict annihilator of `z` on the uniform Jacquet module
of `π`. By the stages isomorphism `kpLeviParabolicStages`, this is a strict
annihilator on the Jacquet module along `I ⊆ J` of `X`, the Jacquet module of `π`
along `J ⊆ univ`.

The irreducible subquotients of `X` are detected by restriction to `M̃_I`:
`X` is a subquotient of the Jacquet module of the uniform cuspidal induction
(`kpNormalizedInductionShapeIso` and exactness of `kpLeviJacquet`), so
`kpUniformJacquet_detects_nontrivial`, with the published geometric lemma
`kpLeviCuspidalGeometricLemma` and stages, applies. Therefore
`hasStrictAnnihilator_of_kpLeviJacquet` lifts the strict annihilator of `g` from the
Jacquet module of `X` to `X` itself. Finally `kpNormalizedJacquetShapeIso`
identifies `X` with the normalized Jacquet module of `π` along `C`, pulled back
along `kpShapeLeviEquiv`, which does not move `g` (`kpShapeLeviEquiv_coe`). A strict
annihilator yields the local strict spectrum condition
(`HasStrictAnnihilator.hasStrictLocalSpectrum`).

## References

- Kaplan, Lapid, Zou, *Classification of irreducible representations of
  metaplectic covers of GL(r)*, Represent. Theory 27 (2023), 1041–1087, §7.1
  after Proposition 7.2 (printed p. 1082).
- Lapid, Mínguez, *On parabolic induction on inner forms of the general linear
  group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016),
  2347–2400 (manuscript arXiv:1411.6310v3), Appendix A (by Lapid, Mínguez and
  Tadić), Lemma A.3 (uniqueness of the reducibility point `s_ρ`).
