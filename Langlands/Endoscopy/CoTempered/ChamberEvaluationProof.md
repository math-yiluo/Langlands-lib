# Proof of the identity test construction

`MainDiagram.chamberEvaluation` proves `ChamberEvaluationStatement`.
Transport the two given image inclusions across the four equivalences.
For each transported map, its value at the identity is the stated
evaluation of $j$ by cancellation of inverse maps. Apply that equality
to the right translate by $x$. Intertwining converts both evaluations at
$1$ into evaluations at $x$. These are exactly the two pointwise laws for
`Reflection.Inclusions`.

Transport the maximal and bottom operators the same way and multiply
by $a^{-1}$ and $b^{-1}$ respectively. The two `ChamberAtOne` integral
identities applied to inverse images of sections are now the identity
tests of `radicalCoordinates`. They give `Lift.Realizes` for the two
quotient pushforwards. Multiplying back by the nonzero scalars produces
`ChamberModels`.

For the family, use the refined Levi equality to put the representative
of the reflection on the bottom left series. `Series.modelLift` takes
this lift to the parabolic model with unchanged representative. At a
point of the open region, `chamberNormalization` gives simultaneous
nonvanishing of the two multipliers on a punctured neighborhood. Intersect
with the region and take an open punctured neighborhood inside the result.
It is nonempty since the complex plane has no isolated points. Apply the
first construction there. Finally `compactIntegral` gives `IntegralLine`
using the common representative map and the two pushforward identities
of `radicalCoordinates`.
