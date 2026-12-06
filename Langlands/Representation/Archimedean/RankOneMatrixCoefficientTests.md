# Middle compact matrix coefficient tests

Restrict the middle representation of a rank-one coefficient model to \(U(r)\). `testFunction` is a matrix coefficient of this representation evaluated at the inverse matrix. The linear span of these functions is an algebra because a product of two matrix coefficients is a coefficient of the tensor product. The trivial model gives the constant function \(1\).

The natural and contragredient middle actions show that the algebra contains all matrix entries and their conjugates. Hence it contains the algebra of unitary polynomial functions used in `UnitaryFinitePolynomial`. Its orthogonality criterion shows that for every nonzero continuous function, at least one of the model coefficients has nonzero integral against that function.
