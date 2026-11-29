# Discriminant factorization on a semisimple slice

`SliceDiscriminantFactorStatement` compares the ambient and centralizer discriminants at
points regular in both algebras. The centralizer of the slice parameter is assumed
complementary to the image of its adjoint endomorphism. The adjoint of the regular point
must be injective on that complementary image. Under these hypotheses, the ambient
coefficient `adjointEta` equals the product of the centralizer coefficient and the
constant coefficient of the characteristic polynomial on the complementary image.

`sliceDiscriminantFactor` uses the direct sum decomposition to identify the ambient
adjoint with the product of the two restricted endomorphisms. The characteristic
polynomial is the product of the characteristic polynomials. Regularity identifies the
two discriminants with trailing coefficients, and the constant coefficient on the
complement is nonzero by injectivity. Multiplicativity of trailing coefficients proves
the factorization. The complementary constant coefficient is the determinant of the
negative restricted adjoint, which varies continuously for the module topologies.
The residue-normalized absolute value gives the corresponding continuous square-root
factor for the orbital normalization over a nonarchimedean local field.

The comparison is the associative algebra case of the discriminant computation in
Robert E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*,
Clay Mathematics Proceedings 4 (2005), §17.11, p. 464. The use of the constant
coefficient fixes the characteristic-polynomial sign. Taking its absolute value gives
the same normalization as the absolute value of the determinant on the quotient by the
centralizer Lie algebra.
