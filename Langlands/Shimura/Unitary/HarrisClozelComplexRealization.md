# Complex Hilbert realizations in the matrix chart

`complexMatrixChart` evaluates the matrix-valued function on the singleton at its unique point. It identifies `ComplexGroup n` with the units of the complex matrix algebra as topological groups.

Given an `IsGKHilbertRealization` for the matrix units with compact subgroup $U(n)$, `complexRealization` gives a `ComplexGroupRepresentation n` on the same Hilbert space. Its action is the pullback by the chart. The compact orbit spans agree by surjectivity of `toCompact`, so the injection of the algebraic module identifies it with the compact-finite vectors (`complexRealizationEquiv`). This identification intertwines the compact and complexified Lie actions (`complexRealizationEquiv_compact` and `complexRealizationEquiv_lie`).

The Lie action is transported by the finite-vector identification and the inverse of `lieEquiv`. For a real tangent $X$, the latter takes the pair $(X,\overline X)$ to $1\otimes X$. The differentiability proof converts entrywise derivatives to a matrix derivative by the continuous linear map from entries to matrices. The orbit map in the open chart of units has ordinary derivative equal to the manifold derivative at the identity. The chain rule along the curve therefore gives the derivative specified by the realization on $1\otimes X$.

## Origin

This is a coordinate conversion derived from `IsGKHilbertRealization` in `GKHilbertClosure` and the compact and Lie identifications in `ComplexGroupGKModule`. The entrywise curve argument follows the construction in `ComplexUnitaryPrincipalSeriesModelProof`.
