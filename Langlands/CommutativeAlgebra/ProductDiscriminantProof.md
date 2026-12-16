# Computing the trace pairing on a product

`Langlands.CommutativeAlgebra.productDiscriminant` proves
`ProductDiscriminantStatement`.

Compute the algebra trace of an element of the product by the matrix of
left multiplication in `Pi.basis b`. Grouping the diagonal entries by
factor shows that the trace is the sum of the component traces. Two basis
vectors supported in different factors multiply to zero. For a pair in one
factor only that factor contributes to the trace of the product. Thus the
trace matrix is block diagonal with blocks the component trace matrices.
Order the factors using a numbering by a finite ordinal, take the determinant
by block triangularity, and reindex the rows and columns of each extracted
block by its original basis index set.
