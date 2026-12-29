# Integral evaluations from simple root values

This internal calculation reduces the valuation tests for the reference cup to tests on the adjoint torus. It is motivated by the use of hyperspecial elements for the absolute normalization in Mœglin–Waldspurger I.6.3 (13), p. 164.

`PeriodChart.UnitRoots` asks for valuation one on each simple root of two elements. The first is the projection of the geometric cochain value at a specified group element, intended to be Frobenius. The second is the geometric point coordinate.

On a simple coroot product the projected coordinates are monomials with exponent matrix the simple pairing matrix. `coordinates` applies its adjugate. Each simple coroot parameter raised to the determinant belongs to the unit subgroup. The determinant is nonzero, so taking valuations shows each parameter is a unit. No invertibility of the determinant in the residue field is needed.

`integral` assumes fundamental weights on the dual torus and phase coordinates in which the distinguished period acts by the identity character of the coefficient units. Every scalar period then acts by an integral power. The left evaluation follows by writing the cochain value as a product of simple coroots. The right evaluation uses the generation of the degree-zero period kernel by simple coroot periods and tests the corresponding roots of the point. These two conclusions give `WordPair.IntegralAt` for all periods.
