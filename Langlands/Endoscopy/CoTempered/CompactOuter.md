# Compact tests for the last reflection

In the reduction by induction in stages, the last reflection is compared
on a fixed intermediate summand. `CompactOuterStatement` gives sufficient
conditions for the `OuterLine` used in `StageRealization`. It specializes
the compact picture and identity tests of `CompactCoefficients` and
`ChamberEvaluation` to a common normalizing multiplier.

`OuterTests` uses the maximal and refined induced families and their
inclusions in a `CompactDiagram`. Only the inclusions and the maximal
and bottom operators are used. `CompactColumn.ofInclusion` allows each
column to be formed from its inclusion by using identities for the two
preceding arrows. One can then take the sorted arrow to be the maximal
one.

The assumptions in the chamber are two individual weak integral
formulas at the identity, with a common Haar measure on the radical.
Both use the same meromorphic multiplier \(c\), nonzero on a punctured
neighborhood of each point. Near a chamber point the tests apply where
\(c\ne0\). For each normalized operator the compact point evaluations
have an entire common denominator and are continuous at zero.
`Series.ContinuousValues` tests this continuity separately for each
flat section, compact argument and linear functional on the value space.

The extension must commute with the two inclusions at zero. The
representation isomorphisms and value formula specify the actual
operators and the embedding of the intermediate summand. These conditions
are retained when passing to the outer line. The conclusion is conditional
on the given compact models, including their common normalization.
