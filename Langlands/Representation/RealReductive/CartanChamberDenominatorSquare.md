# The two chamber denominators as rank-one ray denominators

Assume the zero group is the whole group. This hypothesis applies in particular
to the zero Levi by `zeroLevi_zeroGroup_eq_top`. For a theta-stable Cartan
and a base point $b$ in its Cartan subgroup, the denominator with initial
adjoint eigenvalues at $b$ in `cartanChamberDenominator` agrees with
`cartanSliceDenominator`. Indeed the slice twists give precisely the eigenvalues
at $b\exp(x)$ by `cartanSliceAdjointEigenvalue_mul_cartanSlice`.

With the half sum of positive weights as the exponential shift,
`cartanChamberDenominator_sq` applies the square identity in
[CartanSliceDenominatorSquare](CartanSliceDenominatorSquare.md). The constant
is the product of the negatives of the root characters at $b$ indexed by the
negative letters, hence is nonzero.

Use [RealCartanWallCharts](RealCartanWallCharts.md) to restrict to the split
and compact rays. On the compact side, `compactWallPoint` supplies the same
base point in the inverse Cayley Cartan subgroup. Its Lie algebra is theta
stable, so the square identity applies there as well. Smoothness follows by
composition with each linear chart. Consequently `splitWallDenominator` and
`compactWallDenominator` satisfy `IsRankOneRayDenominator` for the two
directions, with the respective half sums.
