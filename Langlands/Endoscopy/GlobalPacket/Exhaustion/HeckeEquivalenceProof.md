# Symmetric Hecke comparison on a discrete fibre

`heckeEquivalence` proves `HeckeEquivalenceStatement`. That statement is
an implication from `TraceMatchStatement`, `TraceEquivalenceStatement` and
`SumEquivalenceStatement`; the proof applies these hypotheses and uses no
proof of any of them. It imports `ApproximatesLocalKernels.approximate`
from the module `OrdinaryDetectionProof`. Linearity of the
integrated operator in its weight follows from Bochner integration, and
orthogonal compression preserves linearity. Use these maps on the common
space of symmetric tests for the canonical right action compressed to
`SelectedTrace.space (D.parts q t c)` and for each indexed realization.
The integrated action agrees with the given `act` by its defining integral.
The bound by the integral of the absolute value of the test is independent
of the occurrence since all the actions are isometric.

On each occurrence, `ApproximatesLocalKernels.approximate` gives an
integrated test whose value at a nonzero vector differs from that vector
by less than its norm. Hence the common kernel is zero. For a vector of
the canonical fibre use the same argument in the ambient quotient space.
Orthogonal projection does not increase the error and fixes the original
vector, proving the zero common kernel assertion also for the compressions.

The simultaneous image of the linear maps forms a complex star algebra by
the joint product and adjoint hypotheses. Apply the hypothesis
`SumEquivalenceStatement`, together with `TraceMatchStatement` and
`TraceEquivalenceStatement`, with the trace class and character
assumptions to this algebra, and evaluate
the resulting intertwining identity on the image of each test.
