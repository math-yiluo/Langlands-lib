# Transporting individual solutions in both directions

`LeviCosets.SolutionComparison` means that for every elliptic label of a
representative Levi the matching equations for two given orbital classes
are equivalent to those for their images in the corresponding pair
coordinates. On the source one undoes the source identification and
applies the chosen Weyl element. On the stable side one applies the
alignment. No existence of solutions is assumed.

For an individual `SourceLevi.RowChange`, `partner` maps the projected
elliptic point by the auxiliary chart and lifts by surjectivity of the
new projection. Strong regularity follows from norm alignment. Together
with `RowChange.paired` this gives partners in both directions.

For any such pair, `RowChange.onClass` computes the transformed row
functional. The rational normalizer gives a bijection of the supports.
The term computation in `NormalizerMatching` transports each orbital
evaluation and its coefficient, including the centralizer index,
character and factor. After reindexing the finite sum, the row functional
is multiplied by precisely the unit multiplying stable evaluation in
`StableSpace.Change.eval`. This proves `RowChange.solves_iff` by using a
partner for each row and cancelling the unit in the reverse direction.
The argument also covers empty supports.

`Transporter.solves_iff` allows the two lists to name the same source
separately. Applying it to each chosen transporter proves
`EllipticTransport.solutionComparison` for the resulting coset data.
This is the solution-level form of the auxiliary change and normalizer
comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.4, pp. 62–63 and I.4.11(i)–I.4.12, pp. 95–97.
The normalization, volume and chart data remain hypotheses of the
underlying comparisons.
