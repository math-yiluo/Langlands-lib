# The trace scale of Haar measure in unitary block coordinates

The linear equivalence `unitaryProductBlockFactorLieEquiv` takes a block
Lie algebra element to its components in the skew Lie algebras of the
signature factors. Its inverse assembles the components in their original
eigenvalue blocks.

The theorem `eq_smul_unitaryBlockTraceHaar_of_density` compares a Haar
measure of positive trace scale \(c\) with the transported product
`unitaryBlockTraceHaar` of scale-one Haar measures. The theorem identifies
the first measure with \(c\) times the second.

Choose a real basis in each factor and carry their product basis to the
block Lie algebra. The exponential in the ambient block matrix algebra
acts componentwise, so a coordinate box in this basis exponentiates to
the product of the factor exponential boxes. Its measure for the
transported product is the product of their measures. The Gram matrix
of the real trace form in the same basis is block diagonal, so the
square root of the absolute determinant also factors. This proves that
the product measure has scale one on the chosen boxes. Haar uniqueness
makes the given measure a scalar multiple of the product. Comparing the
limits on these boxes identifies the scalar as \(c\), since the trace
Gram determinant is nonzero.
