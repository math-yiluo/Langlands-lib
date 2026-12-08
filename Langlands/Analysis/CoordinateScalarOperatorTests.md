# Test actions of coordinate scalar differential operators

The value of `CoordinateScalarOperator.action` at a point depends
only on the germ of the input there, because all the iterated
Fréchet derivatives have this property. Its topological support
is contained in that of the input, since each iterated derivative
vanishes off that support.

`CoordinateScalarOperator.testAction` applies the operator to a
complex-valued smooth compactly supported test on an open domain.
It assumes that all the coefficients are smooth on the domain.
Smoothness of the result there follows from the finite derivative
formula. At a point outside the domain, the support property gives
a neighborhood where the result vanishes, hence the result is
smooth there as well. The same support bound gives compact support
contained in the test domain.
