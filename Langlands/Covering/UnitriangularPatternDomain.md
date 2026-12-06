# Product domains for adelic unitriangular pattern subgroups

For a number field and a decidable transitive entry pattern,
`patternAdeleDomain` is the box in which all allowed entries belong to
`adeleCovolumeDomain`. The box is Borel and is contained in the compact
box obtained by taking the closure of the scalar domain in each entry.

To move an adelic matrix into this box, multiply it on the left by a
rational matrix of the same pattern. Each resulting entry is the sum of
its rational coordinate and a correction depending on rational coordinates
of smaller gap. The scalar domain selects a unique rational coordinate
for each value of the correction. Iterating this selection along the gaps
therefore gives the unique rational multiplier. This proves that the
box is a fundamental domain for the rational subgroup.

The measure `patternAdeleMeasure` is the image of the scalar product
measure in the entry chart. For a σ-finite scalar measure its restriction
to the box is the image of the product of the scalar restrictions.
If the scalar measure is also invariant under addition, the chart's
measure-preserving translations give left and right invariance on the
pattern group. A scalar Haar measure of covolume one gives the box volume
one, by the product measure formula. These are the entry product measures
used in the unipotent integration of the Borel constant term.
