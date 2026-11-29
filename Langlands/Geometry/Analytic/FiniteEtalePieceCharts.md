# Small chart spectra of full recognitions and finite étale pieces

The field `K` is a complete ultrametric normed field, possibly with the trivial norm.
The results hold for saturated presentations in `SaturatedAtlasPresentation.{u, v, v}`
and affinoid atlas presentations in `AffinoidAtlasPresentation.{u, v, v}`, with
independent field universe `u` and space universe `v`. The small chart spectrum
of a chart `i` of a saturated presentation `A` is `A.smallChartSpectrum i`, with
its strong inclusion `A.smallChartSpectrumInclusion i` (module
`FieldPointRepresentativeChartFactorization`).

## Results

- `SaturatedAtlasPresentation.smallChartSpectrumInclusion_comp` identifies
  `A.smallChartSpectrumInclusion i ≫ f` with
  `SmallAffinoidSpectrum.map (f.pullback i j h) ≫ B.smallChartSpectrumInclusion j`.
  Here `f : A ⟶ B` is strong, and `h` says `f(range i) ⊆ range j` for the two
  charts.
- `SaturatedAtlasPresentation.smallChartSpectrumInclusion_comp_fullRecognition`
  gives the analogous identity for a strong map `g` between the local-domain
  saturations of `P` and `Q` and recognized subsets `V` of `P` and `W` of `Q`
  with `g(V) ⊆ W`. The composite of the localized inclusion into
  `ofFullRecognition P` and `g.fullRecognitionLocalizedHom` equals the
  localized small-spectrum map of `g.fullRecognitionPairs.pullback V W h`
  followed by the localized inclusion into `ofFullRecognition Q`.
- `AffinoidAtlasPresentation.StrongHom.IsEtaleAllPieces.exists_surjective_finiteEtalePair_open`
  adds to `IsEtaleAllPieces.exists_surjective_finiteEtalePair`
  (module `FiniteEtaleCoverRefinements`) the equation `P = V ∩ g⁻¹(W)`
  for the source piece `P` and an open neighbourhood `V` of the given point.

## Proofs

The first result composes the published `SmallAffinoidSpectrum.chartMap_comp` and
`SmallAffinoidSpectrum.map_comp_chartMap` with identity coefficient maps. The
second follows the proof of `localizedSmallChart_comp_fullRecognition` (module
`FullRecognitionChartMorphisms`), which also allows independent field and space
universes. It writes the chart inclusions and spectrum map as images under
`localizationFunctor`. The chart `⟨V, W, h⟩` of the admissible net of the
full-recognition pair system is sent to `V` by the net inclusion with identity
pullback and to `W` by the net map with pullback
`g.fullRecognitionPairs.pullback V W h`. The theorem
`localizationFunctor_map_admissibleNetInclusion_comp` identifies the net
inclusion followed by `g.fullRecognitionLocalizedHom` with the net map.

The third repeats the proof of `IsEtaleAllPieces.exists_surjective_finiteEtalePair`
with the whole space as prescribed neighbourhood and keeps the equation of the
source piece supplied by `IsFiniteEtaleOver`.

## Provenance

The two chart identities use the composition laws for bounded pullbacks and
give the chart square explicitly in the localization. The source-piece equation
from `IsFiniteEtaleOver` is used to show that the source pieces form a quasinet
in `EtaleCoverHomDescentFinite`.
