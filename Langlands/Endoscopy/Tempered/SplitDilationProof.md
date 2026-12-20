# Determinant of the square dilation on the Lie centralizer

`Langlands.Endoscopy.SplitBC.splitDilation` proves `SplitDilationStatement`.
It computes the weights on the odd powers in `splitCentralizer`, for the
regular nilpotent elements of AGIKMS [Appendix D.5](https://arxiv.org/abs/2410.13504v3).

Write $d$ for the matrix size and $i^*=d-1-i$ for the reflection of the
zero-based index $i$. The first $n$ diagonal parameters $t^i/t^{i^*}$
extend to the same formula at every position by the definition of the
diagonal torus, including the middle entry one in odd dimension. The ratio
of consecutive entries is $t^2$. The support calculation
`Principal.opposite_shift` therefore gives $gYg^{-1}=t^2Y$.

The conjugation map on matrices preserves the span of the odd powers.
Its restriction there is injective by cancellation, hence invertible by
finite dimensionality. In the basis $Y^{2i+1}$ for $0\le i<n$ the matrix
is diagonal with entries $t^{2(2i+1)}$. Induction on $n$ gives the sum of
the exponents as $2n^2$, which yields the determinant.
