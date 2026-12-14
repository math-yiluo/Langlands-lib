# Realizing cut tests on the automorphic quotient

`KPTraceCentralTest.RealizesCut` describes an operator on a Hilbert space
carrying a representation of the group. The operator integrates the cut
test. Its image transforms by the given central character and is fixed by
each left symmetry of the original test. If the operator is trace class,
its trace is realized by a trace-class integral on the left quotient with
a measure compatible with Haar measure and counting measure.

`exists_realizesCut` constructs this operator under a unitary identification
with the quotient right regular representation. On the quotient, compact
support and continuity give an integrable test. Central equivariance follows
from `KPTraceCentralTest.central_range` and continuity of right regular
orbits. Central translations commute with left multiplication, so the cut
test retains each left symmetry. `integratedIsometricAction_leftFixed` then
gives the fixed vectors. Transport by the unitary identification commutes
with the vector integral. Conjugating back preserves the trace-class property
and trace by `isTraceClass_isometryConj` and `operatorTrace_isometryConj`.

`exists_kpTraceCoverOperator` applies this construction to the quotient of
the adelic cover by the lifted split centre. For a finite nonzero invariant
measure on the automorphic quotient, `exists_kpSplitCentreQuotient_intertwiner`
provides the identification. The images of central elements under the
quotient map are central by surjectivity. If the test character agrees on
these images with the prescribed adelic character, the operator takes values
in `kpCentralEigenspace`. Restricting that character to the coefficient group
gives the asserted membership in `kpGenuineL2`. The left symmetry conclusion
uses the action of the original adelic cover. Trace class remains a hypothesis
of the trace assertion.
