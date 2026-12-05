# Finiteness of irreducible Harris coefficients

`HarrisIrreducibleCoefficientFiniteStatement` says that the coefficient module
`W` is finite-dimensional over `L` if the algebraic similitude representation
on `ℂ ⊗[L] W` is irreducible. The antecedent is
`Langlands.Shimura.KottwitzReal.IsIrreducibleCoefficient`, the irreducibility
hypothesis in `HarrisArchimedeanFactorStatement`.

The proof adapts
`Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation.finite_of_isIrreducible`.
The field, algebra and representation space here have independent universes.
A basis indexed by a lift of `Fin (Module.finrank K A)` lets the coordinate ring
of the universal similitude live in the scalar field's universe.

The universal similitude sends a nonzero pure tensor \(1 \otimes w\) into the
scalar extension of a finite-dimensional subspace \(W_0\) of \(W\). Naturality
under specialization puts the entire orbit of \(1 \otimes w\) in the image of
the scalar extension of \(W_0\). The orbit spans a nonzero subrepresentation,
which by irreducibility is the whole scalar extension of \(W\). Faithful
flatness then makes the inclusion \(W_0 \hookrightarrow W\) surjective.

`harrisIrreducibleCoefficientFinite` applies this argument with \(K=L\), the
point field \(\mathbb C\), and the algebra \(L\otimes_{\mathbb Q} A\).
`CentralSimpleUnitaryData.finite_rat` supplies finiteness of \(A\) over
\(\mathbb Q\), which base change transfers to \(L\otimes_{\mathbb Q} A\).
