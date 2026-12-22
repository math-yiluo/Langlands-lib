# The induction subgroup and the block diagonal projection

For an integer labeling \(l\), let \(B(X)\) keep the entries \(X_{ij}\)
with \(l(i)=l(j)\) and set all others to zero. This is `FlagPair.blocks`.
The following results relate the matrix parabolic used for induction in
AGIKMS §§1.1–1.3 to `ParabolicPair.inductionSubgroup`, the subgroup
\(Z_G(A)N\) also written \(MAN\).

For a block diagonal \(Z\), `sub_mem_contraction_iff` says that \(X-Z\)
contracts if and only if \(X\) is block upper triangular and \(B(X)=Z\).
This follows by reading the weakly lower block entries. Since the
projection commutes with the grading and hence its exponential \(q\),
`blocks_tendsto` gives
\[
  q^{-m}Xq^m\longrightarrow B(X)
\]
for upper \(X\). The determinants along this sequence are constant, so
`blocks_det` proves that the projection preserves the determinant. For
\(X\) in the matrix image of the group the limit is therefore invertible.
The inclusion of units into matrices is an embedding, so this is also a
limit in the units. All conjugates are in the image, which is closed in
the units. Thus `exists_blocks` gives an actual group element above the
projection.

`mem_induction_iff` proves that \(g\) belongs to the induction subgroup
exactly when its matrix is upper and the projected matrix is the image of
a Levi element \(z\). In the forward direction use the factorization as
\(zn\). Subtracting the matrix of \(z\) leaves a contracting matrix.
Conversely left multiplication of this difference by the inverse Levi
matrix preserves contraction, so \(z^{-1}g\) belongs to the radical.

In particular, if all block diagonal group elements are Levi elements,
`mem_induction_iff_of_levi` reduces the test to upper triangularity.
`mem_induction_iff_of_scalar` applies this under `HasScalarSplit`, and
`mem_induction_iff_shape` uses the `SelfDualBlocks.shape` parabolic when
the labels are monotone. The general test retains the Levi condition even
when some block diagonal elements fail to centralize the split part.
