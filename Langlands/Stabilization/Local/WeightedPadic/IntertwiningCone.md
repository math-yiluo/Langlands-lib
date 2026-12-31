# A convergence region meeting the twisted parameters

`StandardChart.cone_start` applies the geometric averaging bound from
`IntertwiningDecay` to the usual cone estimate for parabolic induction.
The point automorphism is the adjoint action at the chosen twisted Levi
origin. The chart squares at the identity imply that it preserves both
radicals since the two origins coincide. On the common Levi this action
is the rational point automorphism used in `IntertwiningParameters`.
Thus the averaged parameter from `point_average` and all its unitary
translates belong to one open set of unramified characters.

For the initial majorant we take representatives in the open cell and
use a negative power of the matrix norm with exponent strictly beyond
the integrability threshold. The cone estimate at coefficient growth
degree zero applies. The resulting open set and integrable majorant work
for every admissible unitarizable inducing representation. Indeed its
smooth coefficients are bounded. The quotient decay theorems then give
scalar convergence and compact local domination. The squared modulus
identity identifies the scalar domain with the domain of the vector
valued integral. This adapts the convergence step of
`ActualCommonLeviUnitaryContinuation` to the prescribed height quotient.
