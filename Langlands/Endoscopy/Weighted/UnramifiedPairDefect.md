# Descent at an unramified exceptional pair

This is an application of `SingleRootDefect` to the order-two case in
`RootInduction.onePair_of_two`, for the local calculation of Halleck-Dubé,
Lemmas 16.20 and 16.21 (pp. 158–160). The conclusion applies more generally
whenever the specified integral regular parameter has a toral representative
\(Z\) with unramified coordinates and `ToralPoint.OnePair` holds.

Write \(L\) for the inertia fixed field. For an integral local Lie family and
a toral Levi model, `LocalLieFamily.pairDiagonalization` supplies
`LocalLevi.ToralModel.PairDiagonalization` of the pinned Lie vector \(x\).
This means that there is a diagonalizer \(g\) over \(L\) to the prescribed
coordinates, with integral target over \(L\), a compatible Cartan point and
a positive exceptional root. After passage to the separable closure, each
defect \(g\sigma(g)^{-1}\) belongs to the corresponding `exceptionalFactor`
times the integral model subgroup. The proof descends the inertia-fixed
point of `singleRootDefect` and applies `diagonal_mem` to its target.
For regular \(Z\), `PairDiagonalization.finite` gives finite unramified
diagonalization of each geometric conjugate by `finiteDiagonalization`
and `FiniteDiagonalization.of_geometric`.

Suppose the square of the exceptional root value is exhibited by a
`ToralPoint.RootSquare` whose base field value is a square. Then the root
value and its negative are Galois fixed. The exceptional factor is one.
`PairDiagonalization.of_square` lifts each automorphism of \(L/F\) and
uses `towerPoint_mem_modelPoints_iff` to obtain integral defects over \(L\).
Thus `UnramifiedDiagonalization` holds. Integral coset descent gives a
rational translate of the pinned point in the Lie lattice.
`distinguished_mem_iff` compares that point with the chosen representative
of its rational class by a rational transporter. This proves
`distinguished_mem_of_square` for any normalized family under the preceding
assumptions. It proves membership in the support, leaving the size of the
support and the number of double cosets open.
