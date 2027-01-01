# Compact unitary coordinates on a Hilbert block model

This is a reduction of `CoordinateAction` for a standard unitary flag to the compact characters of its factors. It uses the matrices from `ArchimedeanWallHeisenbergDiagonal`, the block decomposition `IsHilbertBlockModel` and the parameter `RealLevi.realUnitaryAssembly`.

The hypotheses are injectivity of the unitary Levi level, agreement of the ambient frame with the matrix of a group element, a Hilbert block model, and two scalar tests. `GLLineAction` tests a diagonal scalar $z$ of modulus one against a complex Weil character. `UnitaryLineAction` tests a scalar $z^2$ against the corresponding matrix entry of the residual parameter at the complex Weil element $z$. This square equals $z/\bar z$. The latter test has no indices in residual dimension zero. Each test is used only for a factor with at most one coordinate.

`tensor_scalar` multiplies the scalar actions on the block factors and the residual factor by applying `TensorRealization.action_eq_smul` to the family indexed by `Option` and separating the factor at `none`.

The level is the negative of `cutLabel`. Its injectivity forces two positions in the same general linear block, or two in the middle block, to coincide. `first_half` places an orbit representative in a left block or the middle by monotonicity and the signs of the block labels. `orbitValue_by_label` writes the exponent as the sum of the two indicators for the label and its negative. Thus `wing_factors` finds $z$ on one left block and identity on every other factor, and `middle_factors` finds $z^2$ in the middle and identity on every left block.

`assembly_scalar` multiplies these actions and uses `unitaryAssembly_block` or `unitaryAssembly_mid` to identify the result with the diagonal entry of the assembled parameter. Finally `coordinateAction_of_lines` chooses the compact zero-Levi element by `compactCoordinate_exists`, pulls it back by the standard Levi equivalence, and applies this calculation to the restriction `Component.onZero` of the inducing representation. The derivation of the two scalar tests from the individual parameter correspondences is separate.
