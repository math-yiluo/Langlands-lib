# Comparing relative reduced norms by matrix coordinates

`Langlands.CentralSimple.relativeNormComparison` proves
`RelativeNormComparisonStatement`. The argument uses the matrix charts in
`UnitaryPoints.exists_surjective_chart` and the embedding decomposition in
`Algebra.SeparableTensor.embeddingEvaluationStatement`.

For each embedding $\tau:E\to\Omega$ over $k$, choose a surjective chart
$C_\tau$ of $\Omega\otimes_k A$ with the specified action of $E$. The
central idempotents of $\Omega\otimes_k E$ act as coordinate projections.
Multiply separate preimages by these idempotents and sum to prove that the
combined map to the product of matrix algebras is surjective. Equality of
dimensions follows from the count of embeddings and the square of the reduced
degree. This gives the isomorphism `charts`. Composing it with the inverse
of the analogous isomorphism for $B$ gives a comparison fixing $E$.

For any two such comparisons, follow both by the same product chart for
$B$. In each coordinate the resulting two maps factor through
$\Omega\otimes_{E,\tau} A$ by `factor`. Their factorizations are isomorphisms
by surjectivity and dimension. The matrix conjugacy theorem
`MatrixAlgebra.exists_unit_conj_of_charts` gives an intertwiner. Multiply it
by a scalar whose power of exponent the matrix size is the inverse of its
determinant. Pull the tuple of determinant-one intertwiners back through the
first product isomorphism. The resulting unit conjugates the first comparison
to the second in the sense of the statement.

To check norms, `component` evaluates the coefficient tensor at $\tau$ and
uses naturality of the reduced norm to identify the result with the reduced
norm on the tensor product over $E$. At $\Omega$ this is the determinant in
the corresponding matrix chart, proving that the conjugator has relative
norm one. Over a test algebra $R$, `testChart` extends the same matrix chart
using `ReducedNorm.splittingMap` and applies `reducedNorm_eq_det_fintype`.
The assumed equality on constant tensors makes the two extended charts agree
after composition with the test algebra map by tensor induction. Their
determinants therefore agree in every component. Injectivity of the tensor
embedding decomposition proves equality of the relative norms.
