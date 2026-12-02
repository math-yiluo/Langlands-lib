# Nearby-cycles exchange on the Fourier chart at infinity

Laumon uses proper exchange and the vanishing of the special restriction of the
Fourier kernel in the proof of Proposition (2.3.3.1), printed p. 161 in
*Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987). The proper exchange there is SGA 7 XIII (2.1.7.1), printed p. 101.
This module proves the two corresponding isomorphisms on the strict chart at
infinity from the maps used in `StationaryPhase`.

## Nearby cycles and vanishing cycles

`isIso_chartVanishingTriangle_mor₂_of_isZero` applies to a complex on any
strict chart of the form `strictChart ι f`. The first vertex of
`chartVanishingTriangle` is the derived restriction to the special fibre. The
triangle is distinguished by `chosenCoconeTriangle_distinguished`. When this
first vertex is zero, `Triangle.isZero₁_iff_isIso₂` gives invertibility of its
second arrow from nearby cycles to vanishing cycles.

`InfiniteFourierNearbyToVanishingReductionStatement` specializes this deduction
to the strict pullback of `infiniteFourierChartKernel ℓ ψ K` for finite `k`, a
prime `ℓ` different from the characteristic of `k`, a nontrivial additive
character `ψ`, and a bounded constructible complex `K`. The reduction takes
`InfiniteFourierChartAcyclicityStatement` as its hypothesis. The proof
`infiniteFourierNearbyToVanishingReduction` uses
`isIso_infiniteFourierChartVanishingTriangle_mor₂`, which extracts the zero
special restriction from the infinity clause of chart acyclicity and applies the
general triangle lemma. This recovers the first condition of
`IsInfiniteFourierStationaryPhase`.

## Proper exchange

`isPullback_pullback_map_fst` expresses base change for a morphism between
objects over a common base. For the strict chart the two cartesian squares are
`isPullback_strictChartSpecialMap` on the special fibre and
`isPullback_traitNearbyGenericMap` on the geometric generic fibre.
The instance `isProper_strictChartMap` gives properness under this base change.
[Strict-chart fibre squares](StrictChartFibreSquares.md)

`boundedConstructible_infiniteFourierChartKernel` starts from the bounded
constructible extended Fourier kernel. Its shift and the two derived scheme
pullbacks, to the trait chart and then to the strict chart, preserve bounded
constructibility. The proper projection at infinity and the two cartesian
squares now meet the hypotheses of `isIso_properExchange_components_padicAlgCl`.
Its nearby-cycles component gives `isIso_infiniteFourierPushforwardExchange`,
for the prescribed pushforward exchange at the strict pullback of the chart
kernel. This is the middle factor of `infiniteFourierExchange`. Its
invertibility holds for any `ψ` and is independent of chart acyclicity.
