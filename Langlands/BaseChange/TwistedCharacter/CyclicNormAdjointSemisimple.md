# Semisimplicity of the twisted adjoint from the cyclic norm

`Langlands.BaseChange.HasSemisimpleCyclicNorm` means the column action of the cyclic
norm matrix is semisimple over the coefficient field.
`Langlands.BaseChange.isSemisimple_twistedAdjoint_of_cyclicNorm` concerns a finite
cyclic extension of fields of characteristic zero with a nontrivial norm on the
base field. If the matrix of the cyclic norm acts semisimply over the coefficient
field, the twisted adjoint acts semisimply on matrices over the base field.

The semidirect product power formula identifies the degree-th power of the
twisted adjoint with ordinary conjugation by the norm. The matrix algebra
identification with the endomorphism algebra transfers the semisimplicity of
this conjugation from `isSemisimple_conjugationOnEnd`.

For scalar restriction, every polynomial in the restricted map is obtained by
extending the polynomial's coefficients and then restricting the resulting
endomorphism. If a power of that polynomial acts by zero, the extended
endomorphism is both nilpotent and semisimple, so it is zero. This shows that the
minimal polynomial of the restricted map is radical and hence squarefree.
Finally `isSemisimple_of_isUnit_of_pow` extracts semisimplicity from the positive
power because the twisted adjoint is invertible and the base has characteristic
zero.

This is an algebraic consequence of the cyclic norm power formula and the
semisimple adjoint and power results. It supplies the semisimplicity condition
needed for the twisted slice at a matrix with semisimple cyclic norm.
