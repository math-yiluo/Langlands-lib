# Weak étaleness of the maps of local Fourier charts

Module `Langlands.Correspondence.Laumon.LocalFourierChartWeaklyEtale`. It proves that the map of
charts `localFourierGlobalChartMap k φ` of every local Fourier phase `φ` is weakly étale: the first
assertion of `LocalFourierChartComparisonStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`; Laumon 1987, Lemme (2.4.2.1), printed
p. 162).

## Results

- `localFourierGlobalChartProjection k φ`: the map `ℙ¹_{X'} ×_{X'} T' → ℙ¹_k` from the global
  chart of the phase, the first projection followed by `ProjectiveSpace.map` of the structure map
  `X' → Spec k` of the global target line.
- `isPullback_localFourierGlobalChartProjection k φ`: the global chart is the product
  `ℙ¹_k ×_k T'`, with projections `localFourierGlobalChartProjection` and the second projection.
  This pastes the pullback square of the chart with weil-conjectures's
  `ProjectiveSpace.isPullback_map` (`ℙ¹_{X'} = ℙ¹_k ×_k X'`) and uses
  `LocalFourierPhase.globalTargetMap_over`.
- `isPullback_localFourierGlobalChartMap k φ`: the square with top `localFourierGlobalChartMap`,
  left the source projection `localFourierSource : T ×_k T' → T`, right
  `localFourierGlobalChartProjection` and bottom `endTraitToProjectiveLine k φ.sourceEnd` is a
  pullback. Its composite with the product square of the previous item is the product square of
  `T ×_k T'` over `Spec k` (by `localFourierGlobalChartMap_comp` and
  `endTraitToProjectiveLine_over`), so `IsPullback.of_right` applies.
- `weaklyEtale_localFourierGlobalChartMap k φ`: the map of charts is weakly étale, as the base
  change of `endTraitToProjectiveLine k φ.sourceEnd`, which is weakly étale by
  `weaklyEtale_endTraitToProjectiveLine` (module `Langlands.Correspondence.Laumon.EndChartEtale`),
  in the preceding pullback square (`MorphismProperty.of_isPullback`; weakly étale morphisms are
  stable under base change).

## Sources

Laumon (1987) states Lemme (2.4.2.1), printed p. 162, as immediate and gives no proof. In each
of its three cases (i)–(iii) the comparison of vanishing cycles is written with the coordinate maps
of both the source and the target end traits. In the Library the global family is first pulled back
to the target trait `T'`, giving the global chart `ℙ¹ ×_k T'` over `T'`, and the comparison is a
pullback along the map of total spaces `T ×_k T' → ℙ¹ ×_k T'` over the identity of `T'`. This
module supplies the geometric property of that map used in the Library: it is weakly étale. The
exchange of nearby cycles with weakly étale pullbacks is a separate result and is not proved here.

The common pullback and weak étaleness theorems are in [Cartesian squares of the infinity-to-zero Fourier chart](LocalFourierInfinityZeroGeometry.md). They apply to every local Fourier phase.
