# Levi-stabilized Jacquet functionals at two-block parameters

`twistedPairSourceEquiv` identifies the two-parameter induction with the ordered normalized product of the two individually twisted factors. The tensor map sends pure tensors to the corresponding ordered pair tensors, as does `balancedShahidiSourceTensorEquiv`.

The parameter \((s_0,s_1)\) moves to the balanced line by subtracting \((s_0+s_1)/2\) from both exponents. By `inducedEval_centerShift`, the change in each induced section value is multiplication by a determinant character. The determinant norm is one at every Jacquet cell point by `determinantNorm_twoBlockCellPoint`, so the ordered section values and their scalar Jacquet integrands agree there.

`hasLeviJacquetIntegral_leviSourceFunctional` transports the stabilized integral graph by this pointwise equality. `hasLeviJacquetIntegral_leviTargetFunctional` applies the same argument to the exchanged section, using `leviSourceFunctional_exchangedVector` to identify its value with the target functional.
