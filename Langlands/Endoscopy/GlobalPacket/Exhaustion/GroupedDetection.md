# Detection by grouped traces of squares

`GroupedDetectionStatement` is an internal Hilbert space criterion for
exhaustion. It combines the orthogonal trace splitting in
`Langlands.Analysis.OperatorTraceOrthogonalCompression` with positivity
and approximation on individual vectors. The intended use is after a
trace comparison on a whole group of labels. For example, symmetries of
the tests can prevent comparison on individual members of an outer orbit.

Let \(H\) be a complex Hilbert space. For each \(j\in J\) take a bounded
operator \(T_j\) on \(H\), an index set \(I_j\), and for each \(i\in I_j\)
closed subspaces \(W_{ji}\subset E_{ji}\subset H\). Define

\[
A_j=T_j^*T_j,\qquad
B_{ji}=P_{E_{ji}} A_j|_{E_{ji}},\qquad
D_{ji}=P_{W_{ji}} B_{ji}|_{W_{ji}}.
\]

Suppose each \(B_{ji}\) is trace class and that for each \(j\) both
unordered sums converge in \(\mathbb C\) to the same \(z_j\),

\[
\sum_{i\in I_j}\operatorname{tr}(B_{ji})=z_j
=\sum_{i\in I_j}\operatorname{tr}(D_{ji}).
\]

Trace class of \(D_{ji}\) follows from trace class of \(B_{ji}\).
No trace-class assumption is imposed on \(T_j\) or \(A_j\) on \(H\).
There is no disjointness or invariance assumption on the subspaces.

The first conclusion is \(T_j x=0\) for \(x\in E_{ji}\) orthogonal to
\(W_{ji}\). The second applies to any closed subspace \(C\subset H\)
containing the images in \(H\) of all the \(W_{ji}\). A vector \(x\in H\)
belongs to \(C\) if for every \(\varepsilon>0\) there exist \(j\) and
\(i\in I_j\) with

\[
x\in E_{ji}\qquad\text{and}\qquad \|x-A_j x\|<\varepsilon.
\]

The selection containing \(x\) may change as the approximation improves.
In a spectral application one must still construct the subspaces, establish
both sums after removing the independent proper terms, and produce suitable
square tests for the vectors to be detected.
