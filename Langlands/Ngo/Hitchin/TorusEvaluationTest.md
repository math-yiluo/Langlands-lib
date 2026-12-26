# Restricting torus evaluation to test parameters

Let $a$ be a Hitchin parameter over $A$ with a `TorusEvaluation` $e$, and
let $R\to A$ be a test scheme. `TorusEvaluation.onTestParameter` gives an
evaluation at `testParameter X a R` on the curve over $R$.
`onTestParameter_extends` proves that if $e$ extends a regular torus chart
then its restriction extends that same chart.

A scheme over the curve on $R$ maps to the coefficient scheme in two ways,
by using the restricted parameter or by composing with the curve map first.
The identity of the test scheme compares these two orders of composition.
The construction restricts the frame along this identity and uses the two
base change equivalences on group points to take a section to a section
of the original specialized group. These changes commute with restriction
of points and frames. Naturality follows from that of $e$. On a regular
frame, apply agreement with the chart and its naturality along the identity,
which leaves each character value unchanged.

This is a compatibility of the formalism for cameral evaluation in Ngô,
*Le lemme fondamental pour les algèbres de Lie* (2010), (4.5.4) and the
following formula, p. 62, and §4.8, Corollary 4.8.1, p. 68. It allows a
single evaluation to serve on every test in the rigidification problem of
§4.5.6. It assumes the original evaluation is given.
