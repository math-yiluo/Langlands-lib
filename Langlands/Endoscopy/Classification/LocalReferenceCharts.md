# Local projection for nonarchimedean transfer charts

For the comparison of the packet assignments in AGIKMS §5.4,
Theorem 5.4.1, `LocalProjection` expresses membership in a
[projected transfer coordinate](LocalReferenceImage.md) by the four
conditions of [the extension theorem](LocalReferenceExtension.md).
This module proves it for two presentations of a `LocalFamily` over
a nonarchimedean local field of characteristic zero.

The main step is `Grading.leadingAt`. The proof adapts the
[target grading argument](../SimultaneousTransfer/TargetGrading.md)
to a tuple compatible at one elliptic datum \(e\). At a regular point
where the top evaluation is nonzero, all irrelevant loci and all
relevant loci of higher degree are avoided. This uses only the
restriction equations at \(e\) and the degree bound there.
For a relevant pair at the current degree, evaluate a further
restriction on a detecting set of nested regular points. Two
applications of the evaluation formula identify each value with a
top evaluation outside the surviving locus. It therefore vanishes.
`TargetGeometry` now places the restriction in the required stable
cuspidal subspace.

`ChartCriterion.coordinate` uses the simultaneous image theorem for
the [chart criterion](../SimultaneousTransfer/ChartCriterion.md)
under `LocalRowComparisonStatement`. `GeometricTransfer.coordinate`
uses the [geometric transfer construction](../SimultaneousTransfer/GeometricTransfer.md)
with `LeviSemisimpleDescentStatement` and `LocalRowComparisonStatement`.
Each `localProjection` proof uses the corresponding source grading,
proper lifting and comparison with constant terms, together with
`leadingAt`. In the second construction the target geometry follows
from the incidence of the target charts.

`PrincipalChart.lift_of_conditions` gives a connected representative
with a principal preimage from the four conditions.
`ReferenceChart.product_of_conditions` applies this description of
the projection to the ambient class and both factor classes. It
requires the product identity on the selected regular rows. These
applications still require charts identifying the relevant orbital
equations with packet matching.
