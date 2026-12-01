# The positive scalar centre of an adelic division unit group

`divisionAdelicScalar` maps the ideles into the actual affine points of the
unit group scheme by scalar multiplication: it is the scalar-units homomorphism
`Langlands.TraceFormula.algebraUnitsScalar` (module
`Langlands.TraceFormula.DivisionAutomorphicGlobalization`) at the coefficient
algebra of full adeles, the units map into the tensor algebra followed by the
inverse affine-points equivalence. `divisionPositiveScalar` uses
this map on diagonal positive real ideles, with finite component one.
The inverse-right-regular representation maps such points to inverse scalar
matrices. On the norm-one subgroup the determinant norm of this image is
one. The idelic norm of a positive scalar is the scalar raised to the degree
of the number field, so the positive scalar itself must equal one.

For a finite-dimensional division algebra the canonical split component
acts through scalars. Choose a nonzero coefficient weight vector for the
inverse-right-regular representation of the split torus. Its image in the
scalar extension is a unit, and cancellation in the weight equation gives
the acting inverse unit as a scalar monomial. A tuple of positive scalar
ideles yields a positive scalar monomial. This proves inclusion of the
canonical positive image in the scalar subgroup.

For the converse, decompose a positive scalar point into the canonical
positive factor and the norm-one factor. The first factor is already a
positive scalar, hence the norm-one factor is a positive scalar too.
The determinant calculation gives the identity as that factor. The original
positive scalar point therefore lies in the canonical positive image.
