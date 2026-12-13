# Fixed units and coboundaries after cyclic extension

Let $L/k$ be cyclic with generator $\sigma$. Over any commutative
$k$-algebra $R$, the fixed units of $R\otimes_k L$ are the units of $R$.
As in `Langlands.TraceFormula.isCyclicAlgebra_tensorCongr`, tensor the
sequence $k\to L\xrightarrow{\sigma-1}L$ with $R$. Exactness gives a
scalar preimage for a fixed element. Applying the same argument to the
inverse and using injectivity of scalar extension proves the unit assertion.

`CyclicTensorHilbert90` asks for every unit of determinant norm one to be
of the form $y/\sigma(y)$. The cyclic algebra theorem proves this over
coefficient fields when $L/k$ is separable. The result is invariant under
isomorphism of coefficient algebras by naturality of the determinant norm
and the generator. For number fields $T/k$, the isomorphism
$T\otimes_k\mathbb A_k\simeq\mathbb A_T$ therefore transports the adelic
result of `SimilitudeCyclicTensorHilbert90` to the tensor coordinates.
These are the two versions used to normalize twisted conjugators.
