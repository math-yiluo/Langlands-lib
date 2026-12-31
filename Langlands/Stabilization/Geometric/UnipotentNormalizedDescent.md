# Normalized measured descent on represented components

The comparison of transfer and Levi restriction in Arthur, *A stable
trace formula I*, §10, pp. 139–140, uses factors with the global
normalization of §4, (4.1)–(4.4). This module gives a sufficient condition
for the comparison on the original places. It combines the parabolic
measure calculation in `UnipotentMeasuredPaths` with the changes of
reference in `UnipotentRowAdjustments`.

A `NormalizedRow` has a measured lift, the source weight identity for
its root factor and Jacobian, and a scalar $t$ satisfying `Adjustment.Along`.
For references $l,m$ and correction $u$ the target test scalar is $t$
times the target weight. The correction for the absolute factors is
$u_v l_v/m_v$, with $l_v,m_v$ the two base factors. `factor` follows
from `MeasuredRow.factorLaw_relative`. By `relativeWeight_change` the
relative weight at a matching point is just $t$ times its relative factor.
For two rows with conjugate lifts, `pair` applies `Along.pair` to those
weights. This uses the same ambient reference on both sides.

`NormalizedFinite` and `NormalizedJoint` supply constant terms, local
matching and identifications of the target components, points, measures
and test values. The archimedean test is joint and uses the product of
the target scalars. `NormalizedDescent.measured` constructs both kinds of
measured charts. The ratio of the two adjustments has the product required
by `balanced_of_relative`. Applying `pair` place by place proves `balanced`.

`CommonDescent` permits fresh data for each pair of represented components.
Given a permutation of these components and the Haar normalization on the
regular lifts, `paired` applies `MeasuredDescent.pairedAt` on each pair.
`mem_comparisonSpan` then allows changes of the height restrictions by
stably null tests. The module assumes the normalized charts and the
permutation when applying these implications. It does not construct local
transfer for arbitrary Levi data or assert existence of such charts.
