# Attained depths and the sum of root offsets

This module supplies the valuation and determinant arguments needed to
recover an apartment point from transported bounds.

Use `FixerTopology.coords` to evaluate the toral component on an integral
basis of the character lattice and to read all the root coefficients.
The toral inequalities on that basis extend to arbitrary characters by
`FixerTopology.le_ord_of_basis`. Hence `rootBound C q d` means that, for
each coordinate \(j\), the valuation of the entry plus its offset is at
least \(d\). The offset is zero on the toral indices and \(q(a)\) at a
root \(a\).

For a vector fixed over the tame field in a chart realizing a transport,
`PositionDescent.coords_mem_of_fixed` puts the entries in the tame field.
By `TameFrame.exists_rat_addValuation` every nonzero entry has rational
valuation. For a nonzero vector \(X\) take the minimum of the coordinate
values with the offsets of the position \(v\) added. The minimum \(q_X\)
is finite and rational. In `exists_depth`, the minimizing coordinate
forces \(\operatorname{ord}(z)\geq d-q_X\) whenever \(zX\) satisfies the
bound at \(d\). Conversely \(X\) satisfies the bound at \(q_X\), so the
scalar inequality suffices.

For `nonneg_sum`, the coordinate map is bijective because any assignment
on the integral basis extends to a toral point. Each source basis vector
belongs to the bound at its own offset. If the adjoint map carries all
source bounds into the bounds with offsets \(q\), its columns therefore
satisfy the inequalities of `SubsystemMotion.det_bound`. The original
root offsets sum to zero by the permutation of roots given by negation.
The determinant of the adjoint map is one by
`Lie.connectedReductiveAdjointDeterminant` and evaluation of the trivial
character on the geometric point. Thus the determinant estimate reads
\(-\sum_a q(a)\leq 0\).
