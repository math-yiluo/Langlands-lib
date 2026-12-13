# Quotient measures for ordinary and twisted similitude charts

`chartQuotientMeasureComparison` proves `ChartQuotientMeasureComparison`
for either multiplier constraint, with a finite nonempty family of relative
similitude groups. The group products and multiplier constraints come from
Kottwitz (1986), §4, pp. 249–250. For the associated elements and twisted
centralizers see Clozel (1990), §6.1, pp. 282–285. The quotient measure
formulas here are derived by disintegration.

## Absolute convergence

At each factor `integrableOrbitalMeasures` uses the ordinary and twisted
orbital measures from `exists_regularOrbitalMeasures`, starting with Haar
on the centralizer of the regular base point. The chosen linear conjugators
witness stable conjugacy on the ordinary side and conjugacy of the norm to
the scalar extension on the twisted side. Conjugation preserves regularity,
and scalar extension preserves it by `regular_baseChange`. The hypotheses
of `unramifiedSimilitudeRegularOrbitalIntegrability` therefore hold.
`unramifiedSimilitudeHaarUnimodular` supplies right invariance of both
ambient measures.

`HasIntegrableOrbitalMeasure.pi` combines these choices for the identity
twist and for the coordinatewise cyclic action. Its product measurable
structure agrees with the Borel structure on each product by second
countability. This gives one integrable normalization on each ambient orbit.

## The chart sums

The ordinary chart is closed. For multiplier one this follows by continuity.
For common multiplier, intersect with the compact open level. There every
multiplier has order zero, so a common scalar belongs to the closed unit
ball, as seen in any single coordinate. Conversely a scalar in that ball
representing the given multipliers is nonzero. The intersection is thus
closed by compactness of the ball and continuity of the scalar embeddings.
Closedness on the open subgroup implies closedness on the whole group.
`isClosed_Jₑ` gives the corresponding result over the extension.

The chart norm fibre calculation with the relative regular class descriptions
supplies `ChartClassIndexing` for both fibres. The ordinary level multipliers
are centralizer multipliers, and the ordinary support condition follows from
membership in the multiplier range. On the twisted side the action preserves
the hyperspecial level. `Bₑσ_inf_map_Kₑ_le` places the eligible level
multipliers in the denominator of the class index, and
`νₑ_mem_of_twistedConj_ne_zero` gives support up to a level multiplier.

`hasChartOrbitalDisintegration_of_integrable` now applies on each side.
It passes to the prescribed Haar measures, normalizes the scalar quotient
pieces to mass one and computes the orbital integral by summing over the
representative fibres. Finally `chartAssociatedCentralizerMeasures` gives
the multiplier identities and transport of the intersection measures for
an associated pair. `Bₑσ_eq_sup` and `Kₑ_map_inf_fixed_le` supply the two
fixed multiplier assertions.
