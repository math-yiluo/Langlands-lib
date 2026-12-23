# Unitary equivalence and the commutant across chambers

For a finite family of isometric inclusions $j_a$ with pairwise orthogonal
images spanning the target, `orthogonalBlockEquiv` is the map from the
Hilbert direct sum given by $x\mapsto\sum_a j_a(x_a)$. Expanding the
inner product of this sum with itself kills the off-diagonal terms, and
the diagonal terms give the squared norm in `PiLp 2`. Surjectivity is the
spanning hypothesis. For two representations admitting the same
`IsOrthogonalBlockSum`, compose the inverse of the first such equivalence
with the second. Both sum maps transport the coordinatewise action to the
ambient action. This gives `IsOrthogonalBlockSum.exists_isometryEquiv`,
including for reducible blocks.

On full real points with basic data and imaginary exponent,
`exists_isometryEquiv_withRegular` identifies the normalized inductions
for two choices of regular direction of the same parabolic split part.
Decompose the induction for the new direction into finitely many
irreducibles. `isOrthogonalSumOf_of_withRegular` gives the same sum for
the original direction, so the preceding construction supplies a unitary
intertwiner.

Both commutants are finite dimensional by
`finiteDimensional_commutant_normalizedInduction`. Apply
`extendCommutant_injective` to the intertwiner and to its inverse. The
two linear injections give equality of dimensions in
`finrank_commutant_withRegular`.
