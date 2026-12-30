# The two wing orders and the normalized comparison

For the lower horizontal arrow of AGIKMS, Theorem 6.5.1,
`FlagTorus.Frame.Rectangle.blockComparison` verifies the geometry
of the nested comparison in a common faithful matrix representation.
It uses the actual wing and exponent functions of the rectangle.

`BlockOrders.Blocks` reads the parabolic by block upper triangularity,
the Levi by block diagonality and the radical by an additional identity
condition on the diagonal blocks of an upper triangular matrix.
`strict_iff` expresses the radical test by comparing with the identity
matrix entry by entry. The bottom order refines the wing order, giving
the three subgroup inclusions in `Blocks.nested`.

The lift and its inverse exchange wings while preserving exponents on
their matrix supports. The transport lemma in `BlockOrders` consequently
identifies the moved lower radical with the strict condition for the
reversed wings. Inside a single wing the two orders coincide, so the
inner radical stays positive. An entry differing from the identity in
the maximal radical would have strictly increasing wing index, which is
impossible in the moved lower radical. Faithfulness gives disjointness.

For compact projection, write a parabolic element as its Levi projection
times a radical element. After conjugation back by the representative,
the first matrix is block diagonal and the second has identity diagonal
blocks for the reversed wings. Their product has the same diagonal
blocks as the first matrix. Thus every entry of the conjugated projection
is zero or the corresponding entry of the conjugated original element.
The same argument applies to the inverse. For a compact open given by
integrality of both matrices this proves the required stability, even
when the lift does not preserve the lattice.

The two matrix descriptions, faithfulness, lift and inverse support
conditions, and lattice description are hypotheses. The single volume
calculation, compatibility of embedding values and analytic normalization
inputs of the nested comparison are still required.
