# Transport of a lifted archimedean cut

Write \(g\) for the archimedean matrix of the projection of a lift.
`archimedeanCutTransport` sends a rectangular cut coordinate \(X\) to
\((g^{-1})_{11}Xg_{22}\), with blocks taken relative to the maximal cut.
A continuous projection gives joint continuity in the lift and the cut
coordinate. For an upper triangular projection, the diagonal blocks \(A\)
and \(D\) of \(g\) satisfy \((g^{-1})_{11}=A^{-1}\) and \(g_{22}=D\).
Moving a lifted pure archimedean cut across that lift therefore replaces
\(X\) by \(A^{-1}XD\).

The archimedean matrix identity follows from block multiplication. The finite
projections agree because the cut has identity finite component. The
archimedean cut projection from adelic rectangular matrices is surjective.
Precomposing with it gives two lifts on the same number-field vector space,
and `eq_of_comp_eq_on_divisible` identifies those lifts when the kernel is
central of finite exponent.

For a block parabolic \(P\), the part of the transported cut joining distinct
blocks projects into its unipotent radical. Transporting this part back across
the inverse triangular lift expresses the conjugate as a lift of the same cut.
Normality of the radical inside \(P\) gives the radical membership of its
projection. A function invariant under those lifts therefore has the same value
as when only the entries within the individual blocks are retained.
