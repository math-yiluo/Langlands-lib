# Extending the coefficients of a diagonal chart

Let $e:B\simeq M_I(D)$ be a $k$-algebra isomorphism and $S$ a commutative
$k$-algebra. `tensorMatrixChart e S` is an $S$-algebra isomorphism
$$S\otimes_k B\simeq M_I(S\otimes_k D).$$
It composes the scalar extension of $e$ with
`KottwitzLocal.tensorMatrixEquiv`. The latter is given over $k$.
The formula on entries $s\otimes x\mapsto (s\otimes e(x)_{ij})_{ij}$
shows that the composite takes $s\otimes 1$ to the corresponding scalar
matrix, giving the required $S$-algebra structure. `tensorMatrixChart_mulVec`
checks the action on a column of simple tensors by distributing the tensor
product across the row sum.

`IsDiagonalChart.baseChange` carries a diagonal adjoint chart to one for
the extended involutions and the entries $1\otimes c_i$. The inclusion
preserves units. On a pure tensor the adjoint equation follows entry by
entry from the original one, since the diagonal matrices multiply a single
row or column at a time. Additivity then proves the equation on the tensor
product. Over $k=\mathbb Q$, `IsDiagonalChart.isometryEquiv_extendUnitary`
uses the column formula to identify the action of `extendUnitary` on
$s\otimes v$ with $s\otimes g(v)$ in the original coordinates.
