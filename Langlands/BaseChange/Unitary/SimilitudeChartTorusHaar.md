# Normalized Haar measures on the chart tori

The module `Langlands.BaseChange.Unitary.SimilitudeChartTorusHaar` constructs, for a
`SimilitudeChartDatum D` and a chart constraint `c`, Haar measures on the chart tori
`D.chartTorus₀ c` and `D.chartTorusₑ c` that give the chart torus levels
`D.chartTorusLevel₀ c` and `D.chartTorusLevelₑ c` volume one. This is the measure part of the
last clause of `ChartSatakeComparison`:

- `SimilitudeChartDatum.exists_chartTorusHaar c`: there are `μ₀` on `D.chartTorus₀ c` and `μₑ`
  on `D.chartTorusₑ c`, both `IsHaarMeasure`, with `μ₀ (D.chartTorusLevel₀ c).carrier = 1` and
  `μₑ (D.chartTorusLevelₑ c).carrier = 1`.

The measures are `chartTorusHaar₀ c` and `chartTorusHaarₑ c`, Mathlib's `Measure.haarMeasure`
normalized on the chart torus level (`chartTorusLevelCompacts₀ c`, `chartTorusLevelCompactsₑ c`
as `PositiveCompacts`), with `isHaarMeasure_chartTorusHaar₀`, `chartTorusHaar₀_level` and their
extension versions. In Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp.
282–285) the Hecke algebras of the chart groups are normalized by their hyperspecial levels; the
chart torus levels play the same part for the Satake transforms on the chart tori.

## Compactness of the chart torus levels

The chart torus level is the set of chart torus points whose image in the product lies in the
product of the hyperspecial groups. It is open (`isOpen_chartTorusLevel₀`), since the torus
points of the product level form the finite product of the open torus levels
(`comap_K₀_eq_pi`, `isOpen_comap_K₀`). It is compact (`isCompact_chartTorusLevel₀`): the torus
points of the product level form a compact set (`isCompact_comap_K₀`), and on it the chart
torus is cut out by a closed condition (`exists_isClosed_inter_chartTorus₀`).

- For `c = .one` the chart torus is the set where the multiplier coordinates
  (`torusMultiplier₀ t i`, the multiplier of `t i` in `F i`) are all one; this set is closed,
  as the multiplier of a similitude group is continuous
  (`SimilitudeModel.continuous_multiplier` from `SimilitudeLocalConjugacy`).
- For `c = .common` the multipliers must be the image of one scalar `a ∈ F₀ˣ` under the maps
  `F₀ → F i`. On the product level all multipliers have order zero
  (`multiplierOrd₀_ν₀_of_mem_K`), so `algebraMap F₀ (F i) a` has valuation one
  (`ofInstances_ord_eq_zero_iff`) and `a` lies in the valuation ring of `F₀`
  (`LocalFieldRingHom.valuation_le_one_of_map`). Hence on the level the chart torus is the
  preimage under the multiplier coordinates of the image of the closed unit ball of `F₀`. That
  image is compact, hence closed, because the ball is compact
  (`IsNonarchimedeanLocalField.isCompact_closedBall`) and the field embeddings are continuous
  (`LocalFieldRingHom.continuous_ringHom`). Conversely, a point of that image is the image of a
  nonzero `a`, since multipliers are units.

The extension side is the same with the étale algebra `D.extension.L`, a finite product of
local fields, in place of `F₀`. The coordinate maps of the extension scalars
(`scalarRingHomₑ i`, the composite of `includeRight` with the tensor coordinates `D.tensor i`)
are injective (`scalarRingHomₑ_injective`, by flatness over the field `F₀`) and continuous
(`continuous_scalarRingHomₑ`, from `LocalFieldRingHom.continuous_ringHom_pi`). An injective
ring homomorphism of products of local fields reflects the product of the valuation rings
(`LocalFieldRingHom.valuation_le_one_of_injective_pi`), and a preimage `a` of a unit is a unit
because a vanishing coordinate `a j = 0` would force `scalarRingHomₑ i (Pi.single j 1) = 0`.

## Measurability

`borelSpace_T₀` and `borelSpace_chartTorus₀` give the Borel structure of the product torus and
of the chart torus, from the second countability of the similitude groups
(`SimilitudeModel.secondCountableTopology_G`); the measurable structure is the one induced by
`SimilitudeModel.borelMeasurableSpace`, as in `ChartSatakeComparison`.
