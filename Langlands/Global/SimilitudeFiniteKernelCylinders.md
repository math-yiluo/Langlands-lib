# Cylinders in the finite adelic norm-multiplier kernel

The norm-multiplier map of a rational similitude group has closed kernel
over any Hausdorff topological coefficient ring over \(\mathbb Q\). The
same holds for a Hermitian twist. The similitude scheme point comparison
is a homeomorphism with the coefficient point group. The norm-multiplier
scheme is affine, so its points over a Hausdorff ring are Hausdorff in the
coordinate-evaluation topology. The comparison
`restrictedNormMultiplierHom_affinePoints` identifies both raw kernels
with inverse images of the identity under the corresponding continuous
maps of scheme points.

On finite adeles, the norm-multiplier naturality identities commute with
evaluation in each completion. The finite-place evaluations distinguish
points of the target, so membership in either adelic kernel is equivalent
to membership in all the local kernels. The map
`finiteLocalKernelContinuousMap` restricts the continuous evaluation of
similitudes to these kernels. The finite adelic insertion construction
combines any prescribed finite family of local kernel elements with the
identity at the remaining places. Componentwise detection then puts the
resulting finite adelic point in the kernel.

For an order with finitely generated additive group spanning the rational
algebra, the intersection of each completed order level with a closed local
kernel is compact and open in that kernel. The adelic order cylinder in a
closed kernel is the inverse image of the ambient adelic order level and is
also compact and open. These facts give the hypotheses of
`Langlands.measure_cylinder_mul_prod`. Consequently, with adelic Haar
measure \(m\), local Haar measures \(\nu_v\), local kernel order levels
\(J_v\), and open subsets \(U_v=J_v\) outside a finite set \(S\),
the corresponding kernel cylinders satisfy
\[
m(C_U)\prod_{v\in S}\nu_v(J_v)
  = m(C_J)\prod_{v\in S}\nu_v(U_v).
\]
For open subgroups \(U_v\), this gives the same formula on the subgroup
`finiteLocalCylinderKernelLevel`.
The finite-coordinate lift comes from the same insertion construction.
These results derive from the affine point comparison, the order-level
compactness and the finite-cylinder Haar formula.
