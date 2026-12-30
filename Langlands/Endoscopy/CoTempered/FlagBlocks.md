# Rational matrix tests for the two flags

In the lower horizontal comparison of AGIKMS, Theorem 6.5.1, the moving
block determines the outer parabolic and the induction exponents refine
its Levi. `Rectangle.rationalComparison` constructs the comparison of
normalizations from this geometric description and the stated compact,
image and analytic hypotheses.

`blocks_of_dynamic` works over a field with a closed matrix embedding.
For a cocharacter diagonal with weights \(-s_i\), the dynamic parabolic,
centralizer and contracting subgroup are inverse images of the three
corresponding general linear groups of block matrices. Passing from
sections of the affine point to the field preserves and reflects both
zero entries and entries of the identity. Thus an upper block can occur
when \(s_i\le s_j\), a Levi entry only for equal ranks, and a deviation
from the identity in the radical only when \(s_i<s_j\).

For `Frame.blocks` the refined presentation represents the dynamic
parabolic by construction. The composite Levi inclusion represents the
centralizer, and the geometric radical maps onto the dynamic unipotent
subgroup as a subgroup functor. The proof uses these identifications
before taking rational points. Smoothness of the general linear group
allows the closed embedding criterion for the monomorphism. The same
criterion applies to the outer flag with the wing cocharacter.
`Frame.support` and `Frame.support_inv` then give all four entry tests
for `Rectangle.blockComparison`.

The outer series must have the specified three rational subgroups and
the common representative. The compact open must be given by integral
entries of the matrix and its inverse over a subring. The orbit mass,
agreement on the inducing image, cleared values, regularity and the
initial integral comparison remain hypotheses. This construction does
not establish these analytic or packet inputs.
