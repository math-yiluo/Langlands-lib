# Local pushforward of the Levi slice conjugation measure

The Haar factorization in `ParabolicInducingSliceHaar` writes Haar measure in
coordinates \(znk\), with \(z\) in the Levi slice, \(n\) in the nilradical and
\(k\) in the maximal compact subgroup. Sending \((n,k)\) to the unit
corresponding to \(nk\) and transporting the Levi coordinate by
`leviSliceRangeEquiv` gives the factorization used to define
`leviConjugationMeasure`.

The local pushforward is the specialization of
`IsExpLieAlgebra.exists_subgroupOrbit_pushforward` to the linear realization of
the zero group. Its Haar hypotheses follow from `ZeroGroupHaar` and
`ParabolicLeviSliceHaar`. A complement of the Levi slice Lie algebra gives the
projection used to apply the local result. At an ambient regular point,
`ParabolicLeviConjugationJacobian` gives a nonzero transverse determinant.
The determinant-weighted measure on each such neighbourhood pushes forward to
Haar measure restricted to its image. Transporting back through
`zeroGroupUnitsEquiv` gives the result for `leviConjugation`.

On a representative with Levi coordinate \(z\), the absolute transverse
determinant is
\(\bigl(J_N(z)\exp(\rho(H(z)))\bigr)^2\), where \(J_N\) is the absolute
Jacobian of the nilradical Lang map. This follows from
`abs_weylDenominator_leviSliceRange`.
