# Matrix size and the discriminant of a unitary algebra

`Cocycle.unitaryCSA` regards the algebra descended in a finite unitary chart
as a central simple algebra over the quadratic center.
`scalarExtension_chartDiscriminantClass` identifies the restriction of the
chart discriminant class to the quadratic center with `m + 1` times the
class of this algebra of degree `2 * (m + 1)`. This is the chart form of
Knus–Merkurjev–Rost–Tignol, *The Book of Involutions*, (10.30) and (10.4)(a),
printed pp. 129 and 116 (PDF pp. 152 and 139).

`even_matrixSize_of_chartDiscriminantClass_eq_zero` works over a totally
complex number field with a given algebra isomorphism to `M_r(D)`, where
`D` is finite-dimensional and division over the quadratic center. If the
chart discriminant vanishes, the equality of period and index over that
center shows that the reduced degree of `D` divides `m + 1`. Comparing
dimensions in the matrix isomorphism then gives that `r` is even. The
period–index input is `numberFieldTotallyComplexBrauerPeriodIndex`, which
formalizes the number-field equality in Platonov–Rapinchuk, *Algebraic
Groups and Number Theory*, §§1.4.1 and 1.5.1, printed pp. 28 and 38
(PDF pp. 38 and 48).
