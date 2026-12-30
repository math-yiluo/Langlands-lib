# Traces of the adjoint action on coarse classical weights

For a classical Levi, several absolute lines may have the same restriction
to its centre. This module derives a trace formula from the triangular
weight calculation in the classical adjoint model. The formula keeps
each absolute line, including when two lines give equal values.

## Triangular coordinates

For a split action, `ClassicalAdjoint.Parameter.TriangularAt w d` means
that a classical group element preserving the Levi blocks conjugates the
parameter value at \(w\) to an upper triangular matrix whose torus
coordinates are \(d\). The conjugator can vary with \(w\).
`exists_triangularAt` follows from the parameter's triangularizer.

For a standard Levi, a compatible split action and a quadratic twist,
`Parameter.trace_weight` computes the trace of the constituent at a
weight \(\beta\) in the initial positive set of a path. It is
\[
  \sum_{\alpha\in\operatorname{lines}(L,\beta)}
    \operatorname{torusOf}(d)(\alpha).
\]
The auxiliary path goes to the negative of the initial set and back,
so every initial weight returns. In the split case the pinned operator
is the identity, as seen through the injective adjoint readout. The
Levi calculation then identifies the constituent action with an operator
having the indicated weights. `LiftScalar.HasWeights.trace` computes
its trace by summing the diagonal in the given basis.

## Complex Weil blocks

For a bounded complex Weil parameter with trivial twist,
`complex_trace_weight` passes from the constituent to its complex
presentation by invariance of trace under equivalence. Induction on the
list of characters uses additivity of trace on products and computes
the trace on each one-dimensional summand.

For a positive direction \(\delta\), `RelativeGrading.complex_trace`
computes the graded trace of `complexList` as `diagonalTrace`. The
formula sums the preceding line sums over the weights in the fibre
of \(\delta\), multiplying each by \(t^{\deg(\beta)}\).
Positivity of the direction places each weight in the initial set.

`complex_expansion` assumes that at every Weil element one can choose
triangular coordinates for which this polynomial agrees for all real
\(t\) with a second list of graded characters. If the proposed positions
pass `ReadsComplex` for those characters, `expansion_of_complexTrace`
gives the expansion of the standard blocks in the proposed order.
