# Smoothness of the signed pullback over regular support

`kpArchRegularSmooth` proves `KPArchRegularSmoothStatement` in the atlas lifted along the composite of `kpPureArchimedeanProjection` and `archimedeanGLCoordinates`.

## The covering argument

For even degree, regularity of the local power implies that the original trace is nonzero. Near this point the trace stays nonzero. At a real place the arithmetic quadratic symbol is determined by negativity of the negative determinant and of the trace in real coordinates. Both tests are locally constant. At a complex place the symbol is trivial. For odd degree the correction is identically one. This proves `rootSign_locally_constant`.

The ordinary power lift is continuous because its composite with the quotient projection from the local cover is the continuous power map. Multiplying by the locally constant signs and applying `continuous_kpArchAssembly` gives `power_continuousAt`. The finite central covering projection followed by mixed coordinates is a local homeomorphism, so `MonoidHom.lieGroup_liftedChartedSpace` gives the Lie structure. The composite of the corrected power with this projection in coordinates is simply $x\mapsto x^n$ by `kpArchCorrectedPower_projection`. Induction using smooth multiplication proves smoothness of that composite. The criterion `IsLocalHomeomorph.contMDiffAt_liftedChartedSpace_iff` now applies.

## The ordinary kernel

At each infinite place, pass to the isometric real or complex model field. The corresponding matrix entries in mixed coordinates are real linear functions of the ambient matrix. In rank two the Weyl discriminant is $4-\operatorname{tr}(x)^2/\det x$. It is smooth at invertible matrices and nonzero at regular semisimple matrices. Taking its norm, the power given by local multiplicity and the positive square root preserves smoothness at these points. The finite product gives `rootWeyl_smooth`, and `rootWeyl_ne_zero` gives the nonvanishing needed for division.

For a root of the projected closed support, the power is regular by hypothesis and so is the root. Smoothness of the two Weyl factors and of the corrected lift proves smoothness of the test there. The projected closed support is compact and closed. Outside its inverse image under the power map the pullback vanishes on a neighborhood. Finally `kpArchRegularLift` supplies compact support, giving an element of `SmoothCompactKernel`.
