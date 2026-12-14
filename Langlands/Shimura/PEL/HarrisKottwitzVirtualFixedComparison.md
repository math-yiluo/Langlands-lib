# Invertible comparisons from spanning fixed vectors

The parameter of a comparison can be required to be fixed under an additive
operator, such as a semilinear Frobenius. `exists_fixed_bijective` shows
that when the fixed parameters span and some comparison is invertible, an
invertible comparison can be obtained from a fixed parameter. The map from
parameters to comparisons is linear over a field of characteristic zero.

Use the given invertible comparison to identify the target with the source,
and write its parameter as a finite linear combination of fixed ones.
In a basis the determinant of such a combination is the polynomial
`comparisonDet`. It takes the value one at the given coefficients. The
natural numbers have infinite image in the field, so the polynomial cannot
vanish on every tuple of natural numbers. Using natural coefficients keeps
the parameter fixed by additivity, and a nonzero determinant gives the
required bijection.
