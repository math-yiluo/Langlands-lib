# A reference chart for the ordered transfer

The ordered comparison in AGIKMS §5.4 (pp. 102–103) uses the normalized
matching of §1.6 (pp. 21–22). This module constructs the three-coordinate
`Transfers.ReferenceChart` of `LocalReferenceImage` at the original choice
on one atlas. It uses the full source group and the two connected target
groups in positive, negative order.

## From measured classes to normalized rows

`Charts.ReferenceData` specifies the ordered orbits, the correspondence of
their class lists with rational classes, and the measured source and product
orbit comparisons of `AubertProductOrbits`. The common scale of each pair
of raw sums is required to equal the square root of the target discriminant
at the projected point. The ambient transfer coordinate uses the same
matching datum. Both principal entries are `Atlas.FactorEntry` data on the
given atlas.

`ReferenceData.paired` applies `orderedOrbital` to the source pulled back
along the translated component chart and the tensor pulled back along the
product chart. The comparison of quotient integrands follows from the
specified point maps and measured orbit identifications. `Charts.embedding`
and `Transfer.matching` give the equivalence between the table's matching
predicate and the ordered orbital equations. The source formula from
`orderedOrbital` is the raw transfer sum multiplied by the class scale.
The scale hypothesis and `Transfer.matching` turn it into the normalized
matching row on the same test.

## Equality of source ranges

For each ordered row the proof selects a rational regular row above it by
surjectivity of the class comparison. `Datum.AtCoordinate.row` carries this
row to the ambient diagram using the given identifications of the matching
objects and test systems. `ReferenceData.evaluate` applies the source
formula with zero tests on the two target factors. It needs no assumption
that this pair matches the source.

Every supported source test therefore gives a diagram vector. Conversely,
`Charts.source_bijective` with `TrivialEndpoint` gives a supported preimage of
the transported diagram test. This proves `ReferenceData.range` on the
prescribed component, including the orthogonal endpoint.
`ReferenceData.chart` combines the range and matching equivalence with
the two principal charts constructed in `LocalAubertPrincipalChart`.
The class identifications, measure comparisons, discriminant weights and
compatibility with the three simultaneous transfer coordinates are inputs.
