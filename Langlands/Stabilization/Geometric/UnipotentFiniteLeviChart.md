# Finite Levi coordinates and ordinary orbital integrals

The Levi comparison in Arthur, *A stable trace formula I*, §10 pp. 139–140, involves constant terms and normalized orbital integrals. This module gives the change of variables on the ordinary side at a finite place of a number field. It derives the two scalar inputs of `Parabolic.Common.normalized` from `LeviCoordinates` for identity twists.

`weight_eq_sqrtDiscriminant` compares the weight of `LocalTestData` with `sqrtDiscriminant`. The first uses the lowest nonzero coefficient of the shifted characteristic polynomial and the adelic norm on units. The second uses the determinant on the quotient by fixed vectors and the residue-normalized absolute value. `Conventions.weylComparison` identifies the determinants for a semisimple point of the identity twist with the finite outer order condition. The norm computation uses the completion valuation and the residue cardinality of the prime ideal, as in the comparison of heights in `HeightComparison`. It transports the valuation relation from the existing $p$-adic realization by `FiniteCompletion.topologicalData_valuativeRel_eq`.

`FiniteLeviChart.parabolic` assumes that the chart origin is the identity. It takes the Levi homomorphism, radical, radical measure, action and half modulus from the coordinates, with a Haar measure on the compact subgroup of the ambient local tests. The identity twist acts by ordinary conjugation. Thus `leviJacobian` yields `Parabolic.Jacobian` at a point $p$ satisfying `L.Toral`, including the formula along every Levi conjugate. `toral_of_regular` obtains this condition from full regular models at $p$ and its image.

For an ambient regular point $r$ equal to the chart image of $p$, `weight` proves
$$
 w_G(r)=w_M(p)\,\rho(p)\,d(p),
$$
where $\rho$ is the positive half modulus and $d$ is the absolute determinant of the radical substitution. The proof uses `leviDiscriminant` and replaces the square root of the modulus by $\rho$ using `leviJacobian`. Together these identities give `normalized`, equality of the Levi orbital integral of the constant term and the ambient orbital integral. This requires `Parabolic.Common`, including the Iwasawa and centralizer measure compatibilities, continuity of the ambient component test, and the pointwise constant term formula for the given Levi test. It does not construct the measures or compare transfer factors.
