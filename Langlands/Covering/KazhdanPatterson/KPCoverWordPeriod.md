# Period limit for the covering word trace

Fix a nonempty selected set of finite places with tame complement,
anti-genuine Schwartz–Bruhat tests at those places, and a smooth compact
infinite kernel. In rank $r+1$ with $r>0$ assume Mezo's first condition.
The function `selectedWordKernel` is obtained by inserting the word of
standard tests and adjoints into `selectedAdelicKernel`. Continuity,
compact support and anti-genuineness follow from `tameWordKernel.spec`
and the corresponding properties of `selectedAdelicKernel`.

Let $T$ be the word applied to `fullTraceTest`, and let $P$ be the
label space at $t$ of a family satisfying `TraceCentralLabels` on the
nonzero finite automorphic quotient. For a `CoverPeriodModel` with
finite volume, `traceTest_period_limit` expresses the trace of the word
applied to `traceTest` in terms of convolution on the rational quotient
of the covering group modulo the split centre. The scale is

$$
  w = \frac{\texttt{coverSplitScale}}
            {\texttt{selectedCoverMass}\,\texttt{traceProductScale}}.
$$

Integrate the geometric diagonal of the split average of the word
kernel over measurable compact sets whose omitted volume tends to zero.
Subtract the integral of the cell diagonal of the transport of $wT$
precomposed with the orthogonal projection onto $P^\perp$. The difference
tends to $w$ times the labelled word trace. The same $w$ works for all
words, kernels and labels at fixed measures and splitting data.

The proof combines `traceTest_projected` with the integrated action in
`tameWordOperator_fullTraceTest`. Positivity of both denominator factors
permits the use of `CoverPeriodModel.split_period_limit`. The limit retains
the complementary contribution and gives no comparison of that term
with the ordinary group.
