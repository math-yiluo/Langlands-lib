# Temperedness and duality at opposite weights

For a family of standard blocks \(X\) and a dimension-preserving operation
\(D\) on Langlands parameters, `TemperedOppositeAt X D χ` requires a
compact closure for the Weil image of \(X_\chi\). For \(\chi\ne0\) it
also requires the opposite block to have the same dimension and the class
of \(D(X_\chi)\). `TemperedOppositeBlocks L X D` imposes this condition at
all standard weights of the Levi, including zero.

This internal condition combines the two standard representation inputs to
reflection of local factors. For ordinary contragredients, `reflected`
combines `BlockPairs.conjugateDual` and `BlockPairs.reflected`. For the
contragredient after conjugation by a quadratic Weil lift, `unitaryReflected`
uses their `UnitaryBlockPairs` counterparts. Both conclusions require the
corresponding block identification and continuity of the pairs.

## Obtaining the two signs from one

A change of basis preserves temperedness by continuity of conjugation.
The inverse transpose preserves temperedness by `TemperedStandardBlocks.dual`.
Consequently, if a tempered block \(A\) has a specified opposite block \(B\)
in its dual class, then \(B\) is tempered too. Applying `dualLClass` to
the class equality and using involutivity of inverse transpose recovers
the equality in the other direction.

For the unitary case, precomposition with the action of the lift \(s\)
preserves the compact bound on the Weil image. Precomposing the given
intertwining identity with the same action and taking dual classes reduces
the reverse equality to conjugacy of \(A\) with its double conjugate.
`QuadraticWeilLift.action_action` gives the inner automorphism
\(w\mapsto (s^2)^{-1} w s^2\), so \(A(s^2,1)\) intertwines these two
parameters. The Deligne coordinate is unchanged throughout.

## Residual blocks

`of_occurrence` bounds the Weil image by that of the Arthur representative
in `RepresentsTemperedParameter` when every Weil value of the given block
occurs on restriction. `of_zero` uses finiteness of the general linear group
in dimension zero. `of_left` extracts the first summand of an `IsBlockSum`
by conjugating and taking the indicated submatrix. This is a continuous
operation on matrices. Applying `MixedBlockShape.boundedOnWeil_of_continuous`
controls both matrices and inverses on the Weil group.

`of_axes` reduces the condition to the block at zero and the two signs
of every coordinate with nonzero restriction, by the definition of
`standardWeights`.
