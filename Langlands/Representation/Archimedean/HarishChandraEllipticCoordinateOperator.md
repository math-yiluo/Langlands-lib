# An elliptic completion of the conormal operator

`coordinateConjugationPowerOperator` gives the coordinate expression
for one infinitesimal conjugation field repeated \(r\) times in a chart
of a real smooth Lie group. The word action formula gives the
iterated derivative of a test on an open domain where the field is
smooth. The word symbol formula gives the \(r\)-th power of the
covector value on that field. If both directions of the chart are
smooth, the coefficients are smooth on its domain.

For a finite-dimensional group of the Harish-Chandra class,
`harishChandraEllipticCoordinateOperator` adds the corresponding
powers for the vectors of the finite real Lie algebra basis to the
conormal operator. The exponent is \(2(\dim\mathfrak g)!\), the
specified order of the conormal operator. The constant \(c\) is
subtracted at order zero, giving the term \(-c\) times the input in
the action. The principal symbol is the conormal symbol plus the
covector powers. Smoothness of both directions of the chart gives
smoothness of the coefficients.

Assume the model is boundaryless and the group is second countable
and Hausdorff with a Haar measure on its Borel measurable space. On
the Harish-Chandra regular part of the domain of a smooth Euclidean
chart with smooth inverse, the operator is elliptic. At a nonzero
real conormal covector the conormal symbol is strictly positive.
For a real covector that does not annihilate the orbit directions,
at least one basis conjugation field has a nonzero covector value.
The added terms are even powers, so their sum is then strictly
positive. The conormal symbol is nonnegative on all real covectors.
