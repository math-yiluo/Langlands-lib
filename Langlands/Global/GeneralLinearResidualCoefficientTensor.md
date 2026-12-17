# From blockwise compact tests to products of cuspidal coefficients

Let $f$ be a complex function on the full adelic Levi attached to block sizes
$d_i+1$. Write $f_{i,m}(y)$ for its value after replacing coordinate $i$ of
$m$ by $y$. The condition `HasBlockCoefficientTests` requires each such slice
to satisfy `HasCoefficientTests` for the realization $S_i$.
`HasReproducingBlockAverages` asks for a compact open finite level and a finite
weight at infinity for each $i$ whose joint average fixes every $f_{i,m}$.
The same test must work for all $m$ at that index.

`HasBlockCoefficientTests.mem_blockCoefficientSpan` proves that these two
conditions imply that $f$ is a finite linear combination of products of
coefficients of the $S_i$, assuming the realizations are trivial on the split
centres. The argument is a consequence of the compact average estimates
and the algebraic tensor evaluation lemma. For each block use its reproducing
test to place every slice in the same `projectedCoefficientSpan`. This space
is finite dimensional by `finiteDimensional_projectedCoefficientSpan` and lies
in the range of coefficient evaluation by `projectedCoefficientSpan_le`.
Apply `exists_tensor_of_finiteDimensional_slices` using the identity maps
on the ambient function spaces. Induction on the resulting tensor reduces
to products of elements of the projected spaces. Lifting each factor through
coefficient evaluation exhibits such a product as a `blockCoefficientProduct`.
