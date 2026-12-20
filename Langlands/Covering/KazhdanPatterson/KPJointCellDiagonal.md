# Trace-class diagonals from shrinking cells

`PeriodCells X` is a sequence of measurable sets such that each neighborhood
of a point contains a member containing the point. A countable topological
basis provides such a sequence in a second countable Borel space. Membership
in the first $m$ sets gives the finite partition `KernelDiagonal.cell`.
For a finite measure $\mu$, `PeriodCells.vector` is the indicator of the cell
about $x$ divided by its measure, with value zero for a null cell. Its inner
product against a vector in $L^2$ is the cell average of that vector.

For any trace-class operator $T$ on complex $L^2(\mu)$,
`PeriodCells.trace_diagonal` produces an integrable $d$ with
\[
  \int d\,d\mu=\operatorname{tr}(T),\qquad
  d(x)=\lim_m\langle v_m(x),T v_m(x)\rangle\quad\text{almost everywhere}.
\]
This form of the diagonal argument in `TraceClassKernelDiagonalCore` and
`TraceClassKernelDiagonalProof` applies to a spectral summand without a
specified kernel. The sequence of measurable sets can stay fixed for all
summands.

Use `exists_traceClass_expansion` to write $T$ as a sum of the maps
$z\mapsto\langle b_i,z\rangle a_i$ with square-summable families.
The diagonal series $\sum_i a_i(x)\overline{b_i(x)}$ converges absolutely
almost everywhere and integrates to the trace by the integrable majorant
$\sum_i (|a_i|^2+|b_i|^2)/2$. For each finite set of indices the products of
cell averages converge almost everywhere by the cell martingale theorem.
The norm of the remaining sum is bounded by the cell average of the
corresponding tail of the majorant. These averages also converge almost
everywhere, simultaneously for all finite sets by countability. Choosing a
finite set with small pointwise tail and then taking sufficiently fine cells
proves convergence of the complete matrix coefficient.
