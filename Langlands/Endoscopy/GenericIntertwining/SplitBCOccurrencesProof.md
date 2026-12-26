# Reading a scalar block in the split Levi

`splitBCOccurrences` proves `SplitBCOccurrencesStatement` for the p-adic central character calculation of AGIKMS v3, Appendix A.6, Lemma A.6.1. The archimedean case is separate.

## The block cocharacter

Take a coordinate $i$ nonzero on the split centre. It cannot be in the residual interval. There the level is zero, so the single-axis or doubled-axis positive coroot, according to the family, annihilates every central cocharacter. Hence $i$ lies in a cut interval $k$.

Two coordinates have equal restriction to the split centre exactly when they have equal level. One implication uses the level cocharacter itself, and the other uses the positive difference coroot for two distinct coordinates of equal level. The level of $i$ is positive and all levels are nonnegative, which rules out the negative restriction. Thus `CentralBlocks.block` at $i$ is the indicator of the interval ending at $k$. The slot indices run bijectively through this interval, so the block equals the sum of their axes.

## Its matrix and occurrence

Use `BC.geometry` to evaluate this central cocharacter at $-1$. In the inverse of `LeviBlocks.leviEquiv`, the entries of the GL blocks are the submatrices on the initial intervals. The torus exponents there are one on the selected interval and zero elsewhere. In the middle submatrix both a column and its reverse lie beyond the initial intervals, so every exponent is zero. This identifies the inverse image as $-I$ in slot $k$, identities on the remaining GL blocks and identity in the residual classical group. Applying the equivalence back proves `GLBlocks.read_scalar`.

The positive standard weight clause of the tempered Levi parameter identifies the slot parameter. The coordinate hypothesis and the sum of axes formula now give the input to `classicalTensorGenerators` for the actual inducing model. Its spanning conclusion gives a nonzero generator since the representation space is nontrivial.
