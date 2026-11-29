# Weak Taylor coefficients of real block multipliers

`RealBlockMultiplierWeakTaylorStatement` concerns a germ of algebraic maps
between two fixed compact-finite real standard modules. The germ is given by a
block Fourier multiplier whose symbol at each integer mode is complex analytic
at zero. The theorem `realBlockMultiplierWeakTaylor` proves weak analyticity for
every algebraic target functional and identifies the Taylor maps with the
block multipliers whose symbols are the mode derivatives divided by the
corresponding factorial.

For a fixed input vector, the maps preserve its compact polynomial degree
bound. On the resulting finite-dimensional target layer, finitely many compact
evaluations express any algebraic linear functional. The compact formula for
the Frobenius map then turns the functional applied to the family into a sum
over a fixed finite set of Fourier modes. Differentiating this scalar sum gives
the coefficient formula. The same finite evaluations apply to the coefficient
maps because they preserve the degree bound.

This is a finite-layer derivation from `blockFrobMap_apply_of_mem`,
`mem_layer_blockFrobMap`, and `isBlockFrobData_blockMultiplierCoefficient`.
