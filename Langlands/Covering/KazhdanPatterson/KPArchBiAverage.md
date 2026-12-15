# Bi-invariant tests and conjugated shears

`biAverage` averages a smooth compact test under independent left and right translations by the unitary group at the chosen infinite place. The measure `unitaryLaw` is Haar because the homomorphism forgetting the inverse matrix maps the compact group of unitary units continuously onto the matrix unitary group. Its probability normalization is inherited from the real or complex compact group.

Left invariance of this measure in each variable gives `biAverage_mul`. The shear integral of the averaged function at $n(x)q(u)$ equals `singular` for the original function. Indeed, the complementary projection commutes with the right compact factor. The compact parameter bound `move_compact` applied to the support of the left average justifies Fubini.

Consequently `conjugate_shear_cancel` gives signed cancellation of the two shear integrals of the bi-averaged split correlations whenever the two place masses cancel. The evaluation point may be conjugated by any single unitary matrix in the selected factor. This is a consequence of bi-invariance and `singular_cancel` and holds for each complementary argument.
