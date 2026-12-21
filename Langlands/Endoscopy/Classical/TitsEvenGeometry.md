# Rational matrices in the split frame of even special orthogonal groups

This module derives the matrix facts used to prove `Even.GeometryStatement` in
`TitsEven`. The setting is the pinned classical representatives of AGIKMS,
§1.7. The arguments here are internal calculations in the matrix model.

Identify the split coordinates with pairs consisting of an index and a side.
A signed permutation permutes both sides in parallel and switches sides at
its sign changes. The parallel permutations contribute a square to the
permutation sign. The switches contribute one factor of $-1$ each. The
monomial lift with the pinned scalars preserves the split Gram matrix and
has determinant one when the number of switches is even. The cocharacter
diagonals also preserve the form and have determinant one. `mono_diag` gives
the action of a lift on these diagonals, independently of its column scalars.

Write $B_r$ for the wing basis at a square root $r$ of the discriminant unit,
and $S$ for the swap of the two middle split coordinates. We have
$B_{-1}=B_1 S$ and

$$B_r=\tfrac12(1+r^{-1})B_1+\tfrac12(1-r^{-1})B_{-1}.$$

If the root is rational we can change basis over the ground field. Otherwise
a rational split matrix $X$ commuting with $S$ descends by $B_1 X B_1^{-1}$,
as both summands intertwine the same two matrices. Conversely, the two
coefficients are linearly independent over the ground field in this case.
Comparing them forces commutation with $S$ whenever a rational matrix reads
as a rational split matrix. This argument works in any given extension
containing $r$. Base change reflects the form and determinant equations, so
the descended matrices give rational group points. `matrix_point` and
`diag_point` apply this to the lifts fixing the last index and the diagonals
fixed by the last sign change, respectively, with these restrictions needed
only in the nonsplit case.

For the lift, fixing the last index preserves the middle pair as a set and
the pinned column scalars at those two coordinates are equal. Together these
give `swap_lift`. For a diagonal the criterion follows from `swap_diag`.
Finally `two_inj` and `diag_inj` allow recovery of the integer exponents by
specializing the torus parameter to $2$.
