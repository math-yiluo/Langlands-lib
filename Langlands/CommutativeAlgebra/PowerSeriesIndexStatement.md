# Index of a lattice on the formal disc

`Langlands.CommutativeAlgebra.PowerSeriesIndexStatement` concerns an injective
linear map $f:M\to N$ over $O=K[[t]]$ and bases of $M,N$ with a common finite
index type. The coefficient field $K$ is arbitrary. The given $K$-action on
$N$ is compatible with restriction of scalars along the constant series map.
For $Q=N/f(M)$ the statement gives finite dimensionality over $K$ and

$$
\operatorname{length}_O Q = \dim_K Q = \operatorname{ord}_t \det [f].
$$

The comparisons take place in the extended natural numbers, so the last
one also asserts that the determinant is nonzero. The dimensions and the
length refer to the actual submodule quotient.

This is an auxiliary lattice statement for Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.6.3, printed p. 46 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
There $M$ is a monogenic order and $N$ its normalization. In the change of
basis for the trace pairing the determinant occurs twice, giving the
coefficient of the dimension of $Q$ in the discriminant formula. The general
linear map formulation here isolates that step. This file states it.
