# Stability and duality of the matrix weight spaces

`matrixWeightPairs` proves `MatrixWeightPairsStatement`. For the
permutation $\sigma$ of the labels given by the identity or negation,
write $D_t$ for the diagonal projection onto block $t$. The entry
condition on $U$ gives $UD_t=D_{\sigma t}U$. Using
$\sigma^2=1$ and multiplying by $U^{-1}$ on both sides gives the same
identity for $U^{-1}$. Reading its $(i,j)$ entry at $t=\xi_j$ proves
`MatrixWeight.Blocks.inv`.

A nonzero entry of a matrix product has a nonzero summand. Apply this
fact twice to a conjugate to track the row and column labels of the
middle matrix. In the outer case the transpose reverses their difference
and the label permutation reverses it again. Left and right
multiplication by $N$ preserve the difference separately. These
computations give stability. The restriction uses the subrepresentation
and the restricted nilpotent endomorphism. Continuity passes to the
subrepresentation by `FiniteRepresentation.isContinuous_subrepresentation`.

The matrix embedding restricts to an injection on each of these
subspaces. Conjugate transpose reverses the weight and stays in the
ambient image. Applying it twice proves the converse image inclusion.
The two restricted embeddings inherit the same conjugating matrices,
outer flags and commutator matrix, so `oppositeRootMatrices` gives the
required equivalence by the trace pairing.
