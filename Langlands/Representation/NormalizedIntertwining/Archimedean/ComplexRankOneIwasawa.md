# Iwasawa factors of the complex rank-one chart

For \(z\in\mathbb C\), set \(R=\sqrt{1+|z|^2}\). The matrix `wn z` with
rows \([0,1]\) and \([1,z]\) factors as
\[
\operatorname{diag}(R^{-1},R)
\begin{pmatrix}1&\bar z\\0&1\end{pmatrix}
\operatorname{diag}(-1,1)\,\mathrm{chartCompact}(z).
\]
The last two matrices form a unitary factor with determinant \(-1\), the
determinant of the permutation in `wn`. The positive diagonal is a
coroot value.

The identity follows from `ComplexGLTwoNoncompact.wn_val` and
`ComplexUnitary.chartCompact_val` by multiplying the four matrix entries.
The upper left entry cancels, and the upper right entry is one by
\(1+\bar z z=R^2\).
