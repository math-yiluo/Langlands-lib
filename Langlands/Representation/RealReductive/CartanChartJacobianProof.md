# Transport of the Cartan coordinate determinant

`cartanChartJacobian` uses `cartanCoordinateJacobian` to select the adapted basis and toral rows. The negative readout comes from `cartanFlagVelocity` applied to the opposite grading. Its negative sign cancels the sign of the lower flag variation, giving a negative block of determinant one.

The computation takes place first in the variable $z$. On the center the adjoint vanishes, and the negative projection vanishes by the filtration criterion in `cartanFlagVelocity`. Thus $e$ fixes the center, the positive parameter rows vanish there, and the complexified matrix rows composed with $e$ have the prescribed central weights. On each ordered positive vector the negative projection is again zero, so the positive block is $M$. The adapted determinant formula now applies.

For the change of basis, expand each column in the adapted basis and take the determinant of the matrix product. Simultaneous reindexing of rows and columns preserves the determinant. Applying $e$ to the transformed columns gives the complexification of the real basis. Its determinant in the adapted basis is the nonzero constant $c$. Finally the complexified matrix rows on these columns agree with the original real-linear rows by the pure tensor formula for base change.
