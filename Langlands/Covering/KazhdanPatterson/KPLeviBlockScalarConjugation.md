# Block scalar tests for Weyl conjugation of a covered Levi

A lift of a permutation matrix normalizing the covered Levi projects
to a permutation matrix normalizing the ordinary Levi. The corresponding
permutation of the coordinates maps each block bijectively to a block.
In particular, conjugation sends a scalar supported in block \(i\) to
the same scalar supported in the image block. The equality of base
matrices follows entrywise from the block label of a diagonal entry.

The powers of their lifts agree under conjugation by
`coveredLeviBlockScalarPower_conj`. If a covered Levi representation is
isomorphic to its conjugate, it therefore has the same scalar on block
\(i\) and its image block. With distinct scalar values on the different
blocks, the coordinate permutation preserves every block and the lift
lies in the covered Levi. This argument uses the Levi-conjugation
calculation in `TotalConjugatingCountProof` and the coefficient-exponent
power construction in `KPSegmentBlockScalar`.
