# The compact part of Kottwitz's `K_∞` is maximal compact

Let `D : CentralSimpleUnitaryData E K A n` be central simple algebra data
with Harris signature charts `C`. Kottwitz's `K_∞` is
`D.archimedeanCentralizer C`, the centralizer in `GG(ℝ)` of the image of
`h₀` (module `Langlands.Shimura.Unitary.SimilitudeArchimedean`). It contains
the real scalars and is not compact. This module shows that its multiplier-one
part is a maximal compact subgroup of `GG(ℝ)` under Harris's rank alternative,
and builds a maximal compact subgroup of the adelic points with this
archimedean factor.

## Statements

- `CentralSimpleUnitaryData.realChartHomeomorph`: the real matrix chart
  `C.realSimilitudesEquiv D.totallyRealBasis : GG(ℝ) ≃ HarrisRealGroup n (E →+* ℝ) C.distinguished`
  as an isomorphism of topological groups (`realChartHomeomorph_apply`).

- `CentralSimpleUnitaryData.archimedeanCompact`: the subgroup of `GG(ℝ)` of
  elements of `K_∞` with multiplier one (`mem_archimedeanCompact_iff`).

- `CentralSimpleUnitaryData.archimedeanCompact_eq_comap`: it is the preimage
  under the real matrix chart of `harrisCompactPart`, the multiplier-one part
  of the matrix-model stabilizer `harrisKInfinity` (module
  `Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact`).

- `CentralSimpleUnitaryData.archimedeanCompact_isMaximalCompact`: assume
  `3 ≤ n` or some real place `i` of `E` differs from `C.distinguished`. Then
  `D.archimedeanCompact C` is a maximal compact subgroup of `GG(ℝ)`
  (`Langlands.CompactIwasawa.IsMaximalCompact`: it is compact, and every
  compact subgroup containing it equals it).

- `CentralSimpleUnitaryData.infiniteArchimedeanCompact` and
  `infiniteArchimedeanCompact_isMaximalCompact`: the same subgroup on the
  infinite adelic points `GG(𝔸_{ℚ,∞})`, through
  `D.infiniteAdelicPointsContinuousEquiv` (module
  `Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints`), is maximal compact
  under the same hypothesis.

- `CentralSimpleUnitaryData.exists_maximalCompact_archimedeanCompact`: under
  the same hypothesis there is a maximal compact subgroup `Kmax` of the adelic
  points `GG(𝔸)` of `D.rationalGroupScheme`
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`) whose archimedean factor
  `{a : ofInfinite a ∈ Kmax}` is `D.infiniteArchimedeanCompact C`.

## Proof

The arguments are direct and do not follow a specific source.

`realChartHomeomorph`. The chart is induced by the real algebra isomorphism
`D.realMatrixEquiv C`, which is continuous in both directions for the module
topologies of the finite-dimensional real algebras
(`IsModuleTopology.continuous_of_linearMap`); on similitudes it acts on the
unit and keeps the multiplier. The construction is the same as that of
`HarrisSignatureCharts.realSimilitudesHomeomorph` (module
`Langlands.Shimura.Unitary.HarrisSimilitudeAdelicComparison`), with the basis
`D.totallyRealBasis`.

`archimedeanCompact_eq_comap`. The chart carries `K_∞` to `harrisKInfinity`
(`realSimilitudesEquiv_mem_harrisKInfinity`, module
`Langlands.Shimura.Unitary.SimilitudeStabilizerChart`) and preserves
multipliers (`HarrisSignatureCharts.realSimilitudesEquiv_multiplier`).

`archimedeanCompact_isMaximalCompact`. Maximal compactness is invariant under
isomorphisms of topological groups
(`Langlands.CompactIwasawa.isMaximalCompact_comap_equiv`). In the matrix
model, `harrisCompactPart_isMaximalCompact` applies, because under the rank
alternative every element of `HarrisRealGroup` has positive multiplier
(`harrisRealGroup_multiplier_positive`, module
`Langlands.Shimura.Unitary.HarrisRealMultiplierPositive`); its positive-rank
hypothesis `0 < n` follows from `1 < n` (`HarrisSignatureCharts.rank_gt_one`).

`exists_maximalCompact_archimedeanCompact`. The similitude group scheme is
connected reductive (`rationalGroupScheme_isConnectedReductive`, module
`Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient`), so its identity is
a parabolic subgroup (`IsConnectedReductive.isParabolicSubgroup_id`) and the
adelic Iwasawa theorem (`AdelicGroupPoints.parabolicIwasawaStatement`)
provides a maximal compact subgroup `K₀` of `GG(𝔸)`. Its finite factor is
maximal compact in `GG(𝔸_f)`
(`IsParabolicIwasawaCompact.isMaximalCompact_comap_ofFinite`). The product
`AdelicGroupPoints.factorSubgroup` of `D.infiniteArchimedeanCompact C` and
this finite factor is maximal compact because both factors are
(`isMaximalCompactSubgroup_factorSubgroup_iff`, module
`Langlands.Global.AdelicMaximalCompactFactors`), and its archimedean factor is
`D.infiniteArchimedeanCompact C` (`comap_ofInfinite_factorSubgroup`).
