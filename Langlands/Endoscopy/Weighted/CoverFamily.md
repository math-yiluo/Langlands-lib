# Simultaneous covering measures for a family of twists

Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, pp. 144–147, chooses the measures at the rational representatives
by conjugation and the central Lie product. The integral decomposes
first over the covering orbits and then over the Levi terms. The
following argument identifies the compatibility needed to carry out
these choices for several twists indexed by the same covering classes.

In `CentralizerArrangement.CoverCells.Heights.Measures`, a `ClassChart`
records the original Lie element $Y$ in the connected centralizer, its
regular toral condition and orbit measure, the map from the Levi group
and `Lifts` for the projected orbit. The chart `atRep` uses the
representative of a refined class. Before any choice of covering
measure, `Agrees` asks that charts with the same label give the same
measure on the connected centralizer after sending $t$ in the stabilizer
to $a^{-1}ta$. For a given family of covering orbit measures, `Normalized`
is the `NormalizedHaar` condition of `ClassPoint` at every chart.

`choose_measures` assumes `CoverLieProjectionStatement`,
`CoverReductionStatement` and `CoverTorusMeasuresStatement`. The
projection and the central product reduction are chosen once. By
`chart_point` the projected Lie point at every chart is the image of
its common label. Take one twist, using positivity of the number of
twists. Surjectivity of its index equivalence provides an original
chart for each label. Apply `OrbitChart.common` there, with regularity
and the toral centralizer supplied by the common representatives.
The equality of projected points and `Agrees` give normalization at
every other chart with that label. Choosing the resulting orbit measure
for each label proves `Normalized` simultaneously.

`choose_faces` uses the positivity in `SurvivingClasses` and then
`Heights.exists_measures` to supply the face measures and comparisons
for that same family. The original charts and agreement of their
transported measures are hypotheses of this construction.
