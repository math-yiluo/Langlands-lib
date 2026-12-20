# Spin above the determinant embedding

`realSpinLinear m` is the continuous homomorphism from `RealCliffordSpin m`
to the real general linear group obtained by projecting to the special
orthogonal group. Its determinant is one and it kills the scalar signs.
`realSpinDeterminant m` is a continuous homomorphism from this spin group
to `RealSLSpin (m+1)`. It projects to the composite of `realSpinLinear m`
with `determinantEmbedding`, and maps each scalar sign to the same scalar
sign in the special linear cover.

This construction aligns the coordinate conventions of `KPTraceSpinBlock`
and `Pullback`. The block inclusion adds a fixed first coordinate, while
the determinant embedding adds a last coordinate. The proof computes the
intertwining matrix using the cyclic permutation with last row multiplied
by $(-1)^m$, so the intertwiner has determinant one. After applying the
block inclusion and `realSLSpinInclude`, conjugate by a lift of this matrix.
The projection formula follows from the intertwining identity. The block
inclusion preserves scalar signs by its formula on Clifford units and on
rotations. Centrality of the kernel of the special linear cover makes
conjugation trivial on these signs.
