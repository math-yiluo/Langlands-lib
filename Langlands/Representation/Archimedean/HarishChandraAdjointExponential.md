# Real adjoint exponentials and the regular locus

`exists_complexAdjointMatrix_eq_exp` realizes the exponential of the
complex adjoint matrix of a real Lie algebra element as the adjoint
matrix of a point in the identity component. For an element \(X\) of
the real Lie algebra, take the boundaryless one-parameter subgroup
with initial velocity \(X\). The derivative of tangent conjugation
along this curve at zero is \(Y \mapsto [X,Y]\).
`complexAdjointMatrixLinear` bundles scalar extension and matrix
coordinates as a continuous real linear map on the finite-dimensional
space of tangent endomorphisms. The bracket formula
on pure tensors identifies the resulting derivative with the complex
adjoint matrix of \(1 \otimes X\).

The matrix curve is multiplicative, and translation propagates
continuity at zero to all parameters. The continuous one-parameter
exponential theorem gives an exponential curve whose generator is
identified by the derivative at zero. The group curve has connected
image through the identity, so its value at parameter one has the
required adjoint matrix in the identity component.

`measure_zero_not_isHarishChandraRegular_of_harishChandraClass` supplies
this exponential condition to the componentwise discriminant argument.
It concludes that the complement of the regular locus has measure zero
for every Haar measure on a boundaryless Harish-Chandra class group
under the given topological and measurable hypotheses.
