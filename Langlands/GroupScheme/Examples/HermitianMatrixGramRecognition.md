# Recognition of Hermitian adjoints on full matrix rings

`adjointRingEquiv` packages the coefficientwise adjoint as an
anti-automorphism. Composing with an anti-automorphism that has the same
effect on scalar matrices gives the coefficient-linear
`adjointLinearEquiv`.

The theorem `exists_hermitian_form_of_involutive_conjugate_adjoint`
recognizes the Gram form of an involution given by an adjoint followed by
conjugation. Squaring the involution makes the corresponding product of
the conjugator and its adjoint inverse central in the general linear group.
It is therefore a scalar unit. Applying the adjoint twice shows that the
scalar has norm one. The unit supplied by Artin's construction rescales
the inverse conjugator to a Hermitian Gram matrix, with the same adjoint.
