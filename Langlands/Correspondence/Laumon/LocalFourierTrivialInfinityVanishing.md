# Vanishing of `F^(∞,∞')` for the trivial character

## Setting

`k` is a finite field, `ℓ` a prime different from the characteristic of `k`,
and the coefficients are the condensed ring of `\bar{\mathbb Q}_\ell`
(`Profinite.padicAlgClRingObj ℓ`). `ψ` is an additive character of `k` with
values in `\bar{\mathbb Q}_\ell`, as in Laumon (1987), (0.2), printed p. 134.
The final results assume `ψ ≠ 1`, the setting of Proposition (2.5.3.1),
printed p. 165. For `ψ = 1` the Fourier transform of the constant sheaf is
not supported at the origin, and the first step below fails.

The input is the trivial lisse sheaf `\bar{\mathbb Q}_\ell` on the punctured
source trait (`ProEtale.LisseSheaf.unit ℓ`). On the line it is represented by
the shifted constant complex `𝟙[1]` on `𝔸¹_k`.

## Premises

The main results are conditional on two Library statements.

- `FourierInfinityStationaryPhaseStatement` (Laumon (2.3.3.1), printed p. 161).
  Only its last part is used: there is a system of arithmetic maps on the
  vanishing cycles of the chart over the target trait at `∞'` for which every
  input satisfies `IsInfiniteFourierStationaryPhase`. Perversity of the input
  is not needed.
- `LocalFourierChartComparisonStatement` (Lemme (2.4.2.1), printed p. 162),
  for the phase `(∞,∞')`: its isomorphism `localFourierChartComparison`
  between the pullback of the global vanishing cycles of `B̄_K[1]` and the
  local vanishing cycles shifted by `[2]`.

## Contents

- `lisseComplexUnitIso`: the complex of the constant lisse sheaf is the unit
  of the derived category.
- `constantShiftInfinityRepresentative`: the restriction of `𝟙[1]` to the
  punctured trait at `∞` is the shifted trivial input `(\bar{\mathbb Q}_\ell)[1]`.
  This is the representative of the trivial line for the phase `(∞,∞')` that
  the chart comparison is applied to.
- `isZero_infiniteFourierTargetNearbyStalkCohomology_constantShift`: for
  `ψ ≠ 1`, the stalk cohomology of the nearby cycles of the transform of `𝟙[1]`
  at `∞'` vanishes in every degree. The arithmetic Fourier transform of the
  constant line restricts to zero on the punctured dual line
  (`isZero_arithmeticFourier_constant_punctured`), so its restriction to the
  geometric generic point at `∞'` is zero. The Library's
  `infiniteFourierTargetStalkGenericSectionsIso` and
  `pointCoefficientSectionsHomologyIso` identify the nearby stalk cohomology
  with the sections of the cohomology of that restriction.
- `localFourierGlobalStrictPoint_infinityInfinity_comp`: the image of the
  closed pair in the global chart at `(∞,∞')` lies over the special point of
  the target trait at `∞'`.
- `isZero_localFourierGlobalStalkCohomology_constantShift`: given stationary
  phase, the stalk at `(∞, s̄')` of the vanishing cycles of the Fourier
  kernel of `𝟙[1]` on the chart at `∞'` (`infiniteFourierChartVanishingCycles`)
  vanishes in every degree. The Library's
  `isZero_infiniteFourierChartStalkCohomology_of_stationaryPhase` transfers
  the vanishing of the target nearby stalk to every chart stalk over it.
- `isZero_localFourierInfinityInfinity_unit`: given both premises and
  `ψ ≠ 1`, `localFourierInfinityInfinity ℓ ψ (ProEtale.LisseSheaf.unit ℓ)`
  is zero. This is the third formula of Laumon (2.5.3.1)(i),
  `F^(∞,∞')(\bar{\mathbb Q}_\ell) = 0`. The chart comparison identifies the
  pullback of the global vanishing cycles with the local vanishing cycles
  shifted by `[2]`. Hence the global stalk cohomology in degree `-1` is the
  degree-one stalk cohomology of the local vanishing cycles at the closed
  pair, which is the local transform. The degree shifts use
  `PointStalkPullbackShift`.
- `isZero_localFourierNearbyStalk_unit_infinityInfinity`: the same vanishing
  for the degree-one nearby stalk `localFourierNearbyStalk` of the local
  `(∞,∞')` kernel of the trivial input, through
  `localFourierNearbyComparisonIso` from `LocalFourierNearby`.
- `localFourierInfinityInfinityUnitIsoZero` is the isomorphism of the local
  transform with the zero module.

## Source

Laumon (1987), Proposition (2.5.3.1)(i), printed p. 165, and its proof on
printed p. 166. Laumon notes that the Fourier transform of
`\bar{\mathbb Q}_{\ell,\mathbb A^1}` is supported at the origin
((1.2.3.1), (1.4.3.2)(iii)). By stationary phase (2.3.3.1) and the chart
comparison (2.4.2.1), the local transform at `(∞,∞')` is computed by the
vanishing cycles of the global Fourier kernel at `∞'`, and so it vanishes.
The Lean proof follows this route. It reads the stationary-phase step at a
single point of the special fibre.
