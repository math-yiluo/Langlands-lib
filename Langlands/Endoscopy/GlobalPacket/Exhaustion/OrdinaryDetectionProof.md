# Proof of the ordinary discrete detection criterion

`ordinaryDetection` proves `OrdinaryDetectionStatement`. That statement is
an implication whose first hypothesis is the abstract Hilbert space
criterion `GroupedDetectionStatement` (at universes `0`, `max u v`, `w`);
its conclusion is the specialization of the criterion to ordinary level
selections on the canonical adelic quotient. The proof applies this
hypothesis and does not use a proof of `GroupedDetectionStatement`. It
uses the scalar approximation hypothesis on the group before comparing
any subspaces.

## Scalar kernels and vectors

`ApproximatesLocalKernels.approximate` works for a representation by
linear isometries on a complex Hilbert space with measurable orbits.
Fix \(x\) with continuous orbit, a finite set \(S\) of places that the
level must contain, and \(\varepsilon>0\). The set where
\(\|\pi(g)x-x\|<\varepsilon/2\) is an open identity neighbourhood.
By `ApproximatesLocalKernels` choose a probability kernel \(b\) supported
there and a test \(f_j\) with \(S\subseteq V_j\) and
\[
\|f_j-b\|_1<\frac{\varepsilon}{2(\|x\|+1)}.
\]
By `integratedIsometricAction_sub_le_of_nonnegative` the action of \(b\)
moves \(x\) by at most \(\varepsilon/2\). Subtract the Bochner integrals
and apply `integratedIsometricActionLinear_bound` to \(f_j-b\).
This bounds the remaining error by \(\|f_j-b\|_1\|x\|<\varepsilon/2\).
The two estimates also cover \(x=0\).

## Grouping and closure

`exhaust_selected` takes `GroupedDetectionStatement` as a hypothesis and
indexes the grouped criterion by pairs \((j,r)\) of tests and groups of
labels. It chooses a square factor for each integrated
operator and uses the two given `HasSum` relations. The definitions of
`summandCompression` and `orthogonalCompression` agree by evaluation.
Take \(C\) to be the closed span of the images of the specified subspaces.

For an arbitrary discrete isotypic part \(Q\), first take the finite set
beyond which some selection contains \(Q\). Approximate each \(x\in Q\)
to arbitrary accuracy at levels containing this set. At each such test
an appropriate block contains \(Q\) and hence \(x\). The second conclusion
of the grouped criterion puts \(x\) in \(C\).
`topologicalClosure_sSup_isotypicParts` now gives the inclusion of the
discrete spectrum in \(C\). Conversely every block is the closed span
of a subset of the isotypic parts, so the opposite inclusion follows
from monotonicity of closure.

## Canonical quotient

Use the canonical isometric right action and its continuous orbits.
`CanonicalSelectedTrace.action_eq` identifies the integrated action of
the bounded realization with `canonicalIntegratedAction`.
`AllowedTest.traceClass` supplies trace class on each block. Thus the
preceding arguments apply with the ordinary level selections and the
specified grouped sums, without restricting the discrete spectrum to
cuspidal vectors.
