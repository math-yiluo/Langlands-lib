# Scalar-weighted matrix powers over the ground field

`Langlands.Endoscopy.Tempered.matrixPowerSlices` proves
`MatrixPowerSlicesStatement`, the matrix form of the trace calculation
for [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.

Give the matrix algebra the entrywise maximum norm, which is
submultiplicative by the ultrametric inequality. Finite dimension gives
completeness of the extension. Its ultrametric inequality pulls back to
the ground field under the isometric algebra map. The group and Lie
space inject continuously into the totally disconnected matrix space,
and the Lie space is complete and locally compact by finite dimension.

Use the linear functional $T=t\circ\operatorname{tr}$ and the scalar
matrices $U_j=u_j I$. Cyclicity follows from the matrix trace identity
and each $U_j$ commutes with all matrices. Since $U_j w^{k_j}=u_j w^{k_j}$,
the assumed independence and spanning conditions are precisely those
of `tracePowerFrame`. That result supplies the continuous family $C$,
its injectivity on the specified locus and the nearby centralizer property.

For each regular term take the square conjugacy at $s^{-1}$ to offset
multiplication by $s^2$. A linear map satisfying the prescribed power
formula at $w$ equals $C_w$ by injectivity of the Lie space inclusion.
This identifies the frame used in each stabilizer mass. Finally rewrite
the invariants as $T(U_j w^{k_j+1})$ and apply `tracePowerSlices` with
the given exponential chart, degree sum, fiber, masses and incidence data.
