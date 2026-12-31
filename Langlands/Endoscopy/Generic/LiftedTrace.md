# Connected traces from unaveraged lifted tests

`Langlands.Endoscopy.Generic.LiftedTraceStatement` strengthens the trace
formula in [`TableCoordinates`](TableCoordinates.md) for use with arbitrary
matching tests. Its source is the averaging formula in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Remark 1.6.2 (3), pp. 22–23. The version here uses the explicit branching
conditions in [`TableChart`](TableComparison.md).

Consider a table chart at a Whittaker normalization of a classical packet.
Assume its involution $c$ is the identity outside the even orthogonal case.
There are realized coordinates in which, for every connected test $f$ and
connected label $a$,

$$
\sum_{d\mapsto a}\Theta_d(\widetilde f)
  = [G:G^\circ]\,\Theta_a\bigl((f+f\circ c^{-1})/2\bigr).
$$

Here $\widetilde f$ denotes transport by the chart and extension by zero.
The left side uses the original test, without any invariance requirement.
This distinction allows the matching equation to be retained on the
original tests when the connected character expansions are averaged.
