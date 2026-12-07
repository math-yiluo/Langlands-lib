# The compact action of the extended Harris Hilbert representation

Section 1 of Kottwitz's *On the λ-adic representations associated to some simple
Shimura varieties* (1992), printed pp. 654–655, gives the similitude equation,
the signature unitary product, and the centralizer of the defining homomorphism.
In positive rank, the real chart takes scalar units to scalar matrices and
preserves the multiplier. It therefore takes the positive scalar coordinate
`scale` to the positive square root of the matrix multiplier. The inclusion of
the projected matrix stabilizer element recovers `normalized`.

`HarrisNormOneHilbertCompactActionStatement` compares the actual stabilizer
action on the extended bounded representation with the extension of the matrix
stabilizer action by the positive scalar character. The two formulas coincide
because the scalar and norm-one coordinates agree in the chart.

The two compact orbit spans of a vector agree. Each vector in its full
stabilizer orbit is a scalar multiple of a vector in its norm-one compact orbit,
and each norm-one compact orbit vector occurs by restricting along the
stabilizer inclusion. Equality of orbit spans gives equality of the subspaces
of finite vectors. For admissibility, restrict each continuous finite-dimensional
test representation along the compact inclusion. A full stabilizer
intertwiner then satisfies the restricted intertwining equations. The
inclusion of intertwiner spaces is injective, so finite-dimensionality for
the norm-one compact action implies finite-dimensionality for the full action.

`exists_hasDerivAt_scalarCharacter` gives the derivative at zero of a continuous central character along the positive real scalar exponential.
