# Evaluation on split regular pairs in the Lie algebra of GL₂

`splitMatrixEvaluation` proves [SplitMatrixEvaluationStatement](SplitMatrixEvaluation.md).
For $X=\operatorname{diag}(a,b)$ with $a\ne b$, the [matrix calculation](SplitMatrixCoordinates.md)
identifies its centralizer with the diagonal maximal torus, shows that its
rational Weyl group has order two and gives half-discriminant $|a-b|_F$.
For every normalized kernel with trace pairing, [the pointwise calculation](SplitMatrixValue.md)
then gives $\psi(ac+bd)+\psi(ad+bc)$ at $X$ and $\operatorname{diag}(c,d)$ for $c\ne d$.

The analytic input is the [explicit Fourier transform of the split orbital integral](SplitMatrixFormula.md),
obtained from quotient integration and one-dimensional Fourier inversion. Comparing
it with `Kernel.Expansion` on a compact open test determines the value at each
regular diagonal pair. This proof applies to the prescribed measures of the kernel
and makes no assumption of a general existence theorem.
