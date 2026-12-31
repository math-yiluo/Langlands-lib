# Proof of transfer through a common Fourier kernel

`rowFourier` proves `RowFourierStatement` for the two Fourier operators
\(T,U\) under `RowKernel`, `RowPatches`, `RowBounds` and \(\gamma\ne 0\).
The proof uses the following fact even when the row set \(I\) is infinite.
If every coordinate of a family of vectors in a finite-dimensional
subspace of \(\mathbb C^I\) is integrable, the vector of coordinatewise
integrals lies in that subspace. To see this, take a linear functional
vanishing on the subspace. Adjoin the proposed
integral to the subspace and apply `LieTrace.ColumnSpan.coordinates`
there. The resulting finite sum commutes with integration, so the
functional vanishes on the integral as well.
The double annihilator criterion puts the integral in the subspace.

For finite interpolation, form the vectors of simultaneous evaluations
on the disjoint union of the two finite lists. Integrate these vectors
at \(p(w)\) against \(k_i(w)\). The result belongs to their span and
the kernel formulas identify its two blocks. The coefficients of this
one span expression serve both lists. For a matching pair of tests,
taking singleton lists therefore gives \(\gamma A_i(Tf)=B_i(Ug)\).

For existence, start with a test \(f\) before Fourier transformation.
Use `RowBounds` for the support of \(Tf\) and `RowPatches` for the
support of \(f\). On the selected rows let \(W\) be the image of
\(g\mapsto (B_i(Ug))_i\) for \(g\) supported in the compact target
bound from `RowPatches`. The annihilator of a compact subgroup containing
this bound gives common open periods for \(Ug\). Howe finiteness then
implies finite dimensionality of \(W\) by `ColumnSpan.finite_image`.

If \(A_{p(w)}(f)\ne0\), the column \((k_i(w))_i\) belongs to \(W\).
Indeed, a functional vanishing on \(W\) is given on \(W\) plus this
column by finitely many coordinates. Choose a neighborhood of \(w\)
where those coordinates of the kernel are constant. A target test from
`RowPatches` gives a vector in \(W\) agreeing on those coordinates with
a nonzero multiple of the column, by the target kernel formula.
The functional therefore vanishes on the column.

Integrate the columns multiplied by \(A_{p(w)}(f)\). The source formula
realizes the resulting vector in \(W\) as \((\gamma A_i(Tf))_i\).
If \(g\) realizes this vector, the clopen cutoff applied to \(Ug\)
preserves the equality on the selected rows and gives zero elsewhere,
where \(A_i(Tf)\) also vanishes. Finally, Fourier inversion on the
reflected test gives surjectivity of \(\gamma T\) since both the
inversion constant and \(\gamma\) are nonzero. Thus every source
test has a single matching target test on all rows.
