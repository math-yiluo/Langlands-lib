# Restricting the comparison to trace zero

`KottwitzHilbert.traceZeroStabilization` treats the division generator of
`TraceDecomposition` over a characteristic-zero nonarchimedean local
field $K$. For a central division algebra $D$ of reduced degree $d$ it
compares the trace of the square on trace-zero endomorphisms of a
$d$-dimensional space with the reduced trace of the square on the
reduced-trace-zero subspace of $D$.

The starting equivalence from `CentralDivision.localDivisionTraceComparison`
preserves linear traces. Thus `onKer` restricts it and its inverse to
the kernels. In even degree `onKerProd` restricts only the first component
of each product to the kernel, retaining the auxiliary field variable.
Invert these restricted equivalences to put the split side first.

In odd degree this gives an isometry of length zero. In even degree
`LinearStabilization.of_involution` converts the additional summands into
one step. Positivity of $d$ makes these lengths congruent to $d-1$ modulo
two, including the case $d=1$.

The split space furnished by the trace comparison is the extension field
$L$ regarded as a vector space. For any prescribed space of dimension
$d$ choose a linear equivalence with $L$. Conjugation by this equivalence
preserves the trace by `LinearMap.trace_conj'` and commutes with squaring.
Restrict to the trace kernel once more and reparametrize the split side.
