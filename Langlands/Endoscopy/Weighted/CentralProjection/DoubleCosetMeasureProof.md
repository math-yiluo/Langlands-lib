# Proof of the sum over covering double cosets

Write \(g=rj(h)\) with \(r\in R\), using `GeneratesModuloCover.factor`.
Suppose the class of \(g\) is in chart \(i\), say
\(g=t a_i j(x)\) with \(t\in T\). Then
\[
r=t a_i j(xh^{-1}).
\]
Since \(T\subseteq R\) and \(a_i\in R\), the element \(xh^{-1}\)
belongs to \(j^{-1}(R)\). Conversely, a decomposition of \(r\) in
the smaller double coset gives membership in the chart by multiplying
its covering representative on the right by \(h\). Existence and
uniqueness of the index in \(R\) therefore give the ambient partition.

`matched_chart` supplies the open embedding and measure identity for
each chart. Their ranges form an open disjoint cover, so restricting
the measure to their union gives the sum of the pushforwards.
`integral_on_charts` gives the corresponding identity for integrable
functions using the same partition.
