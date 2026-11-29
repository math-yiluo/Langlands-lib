# Descent along étale families from finite étale affinoid descent

All declarations are in the namespace
`Langlands.Analytic.SaturatedAtlasPresentation`. The field `K` is a complete
ultrametric normed field, possibly with the trivial norm. Analytic spaces are the
objects of `LocalizedCategory.{u, v, v} (K := K)`, with independent field and
space universes. Index types of families live in an arbitrary universe `w`.

```
etaleCoverHomDescent_of_finiteEtaleAffinoidHomDescent :
  FiniteEtaleAffinoidHomDescentStatement.{u, v} → EtaleCoverHomDescentStatement.{u, v, w}
etaleHomSheaf_of_finiteEtaleAffinoidHomDescent :
  FiniteEtaleAffinoidHomDescentStatement.{u, v} → EtaleHomSheafStatement.{u, v}
```

`FiniteEtaleAffinoidHomDescentStatement` (module
`FiniteEtaleAffinoidHomDescentStatement`) is descent of morphisms to an arbitrary
analytic space along one finite étale spectrum-surjective map of affinoid
spaces. `EtaleCoverHomDescentStatement` (module `EtaleCoverHomDescentReduction`)
is descent along jointly surjective étale families.

## Route

The argument is that of Berkovich, *Étale cohomology for non-Archimedean
analytic spaces* (1993), Lemma 4.1.1 and its proof, printed pp.82–83
(registered as `berkovich-1993-etale-cohomology`). Flat quasi-finite maps are
locally finite over their images, so G-topology gluing and finite faithfully
flat descent give the sheaf condition for coverings by flat quasi-finite maps.
Here the G-topology gluing is given by
published `exists_hom_of_chartCover` and `localizedHom_ext_of_chartCover`
(modules `LocalizedChartCoverGluing`, `LocalizedChartCoverLifts`), the local
finite structure of étale maps is the published
`IsEtaleAllPieces.exists_surjective_finiteEtalePair` (module
`FiniteEtaleCoverRefinements`), and only finite étale maps occur.

## Finite étale pieces

For a family `E j` of strong maps from the local-domain saturations of
presentations `A j` to that of `B`, `FiniteEtalePieceAt E j` records a recognized
subset `source` of `A j`, a recognized subset `target` of `B` containing its
image, and the fact that the bounded pullback
`(E j).fullRecognitionPairs.pullback source target _` is finite Banach,
algebraically finite étale and surjective on Banach spectra.

- For each piece, `spectrumMap` is the localized small-spectrum map of the
  bounded pullback, and `sourceIncl` and `targetIncl` are the localized
  inclusions of the small spectra of `source` and `target` into
  `ofFullRecognition (A j)` and `ofFullRecognition B`.
- `sourceIncl_comp` is the commuting square
  `sourceIncl ≫ (E j).fullRecognitionLocalizedHom = spectrumMap ≫ targetIncl`
  (`smallChartSpectrumInclusion_comp_fullRecognition`, module
  `FiniteEtalePieceCharts`).
- `etale_spectrumMap` proves that `spectrumMap` is étale using
  `SmallAffinoidSpectrum.map_etale_of_finite_pointwiseEtale` with
  `finiteBanachPushout` and `finiteTensorComparison`.
- `surjective_spectrumMap` proves that `spectrumMap` is surjective on points
  using `surjective_localizedSpaceFunctor_map_smallMap`, which follows from
  `SmallAffinoidSpectrum.map_spectrumHomeomorph`.

If every `E j` is étale over all pieces and the `E j` are jointly surjective,
`locallyRefines_finiteEtalePieceTargets` proves that the target charts of
all pieces form a quasinet of `B` by showing that their ranges locally refine
`{univ}`.
At a point `s` of a chart `c` of the saturated atlas of `B`, a preimage of `s`
and `exists_surjective_finiteEtalePair` give a piece whose target lies in `c` and
is a neighbourhood of `s` in `c`. Transitivity of local refinement then gives
the claim using the quasinet of saturated charts.

For each `j`, `locallyRefines_finiteEtalePieceSources` proves that the source
charts of the pieces at `j` form a quasinet of `A j`. Continuity gives a
quasinet of preimages of saturated charts of `B`, and
`exists_surjective_finiteEtalePair_open` refines each preimage by source
pieces that are preimages of the target pieces within open neighbourhoods.

## Proof of the core theorem

`exists_hom_of_strongEtale_family` gives a localized map
`l : ofFullRecognition B ⟶ T` with `(E j).fullRecognitionLocalizedHom ≫ l = m j`
for each `j`. It assumes the `E j` are étale over all pieces and jointly
surjective, and the localized maps `m j : ofFullRecognition (A j) ⟶ T`
satisfy the kernel-pair condition for `(E j).fullRecognitionLocalizedHom`.

1. For each piece `τ` at `j`, `FiniteEtaleAffinoidHomDescentStatement` applied to
   its bounded pullback and to `sourceIncl ≫ m j` gives `l τ` on the small
   spectrum of the target with `spectrumMap ≫ l τ = sourceIncl ≫ m j`. The
   required compatibility follows from that of the `m j` and `sourceIncl_comp`.
2. To prove compatibility of the `l τ`, take maps `a` and `b` from a common
   test space into the target spectra of `τ` and `τ'` with equal composites
   into `ofFullRecognition B`. Pull `spectrumMap τ` back along `a`, and then
   pull `spectrumMap τ'` back along `b` composed with the first pullback
   projection to the test space (`localizedEtalePullbackBaseChange`).
   The composite projection to the source of `a` is étale and surjective on
   points (`exists_point_of_isPullback_of_etale`), and on it both `a ≫ l τ` and
   `b ≫ l τ'` become composites of the `m j` with maps having equal composites
   to `ofFullRecognition B`. Applying `etaleCoverHomExt` proves the equality.
3. `exists_hom_of_chartCover` glues the `l τ` on the quasinet of target charts to
   `l`.
4. For each `j`, `localizedHom_ext_of_chartCover` on the quasinet of source charts
   of the pieces at `j` gives `(E j).fullRecognitionLocalizedHom ≫ l = m j`.
   On the chart of a piece `τ`, both sides equal `sourceIncl ≫ m j` by
   `sourceIncl_comp`, the gluing equation and step 1.

## Proof of the reduction

`etaleCoverHomDescent_of_finiteEtaleAffinoidHomDescent`. Choose an isomorphism of
`S` with the localization of a constructed saturation `ofSaturation B`
(`exists_iso_localizationFunctor_obj_ofSaturation`) and, for every étale `q j`,
a strong étale representative `E j` with an isomorphism of sources
(`exists_strongEtale_representative`, module `EtaleCoverHomExt`). The localized
quasi-isomorphisms `localDomainToFullRecognitionHom` identify `ofSaturation` with
`ofFullRecognition`, and `localizationFunctor_map_comp_fullRecognitionLocalizedHom`
identifies the localized `E j` with `(E j).fullRecognitionLocalizedHom` through
them. Joint surjectivity and the kernel-pair condition transport along these
isomorphisms. The core theorem gives the descended map, and cancelling the
source isomorphisms gives `q j ≫ l = m j`.

`etaleHomSheaf_of_finiteEtaleAffinoidHomDescent` composes this with
`etaleHomSheaf_of_etaleCoverHomDescent` (module `EtaleCoverHomDescentReduction`).

## Provenance

Derived from Berkovich 1993, Lemma 4.1.1 (printed p.82, PDF p.79) and its proof
(printed p.83, PDF p.80), with the Library's chart gluing, finite étale chart
refinements and étale pullbacks in place of the corresponding steps.
