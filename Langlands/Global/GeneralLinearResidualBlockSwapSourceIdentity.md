# The identity Weyl summand of a two-block diagonal pairing

For unequal block ranks, `blockSwapSourceMatching_eq_one` proves that every
matching class from the source to itself is the identity. Composition with
the canonical swap produces another matching class from the source to the
swapped shape. By `blockSwapMatchingWeylIndex_eq_or_one` this composite is
the swap, so cancellation proves the assertion.

`blockSwapSourceDirection` is the real pairing of a transported first-block
parameter with a source coroot. Tensor induction shows that transporting
the parameter commutes with complexification. Linearity then gives the
complex pairing at each point of the line.

For any two ranks `blockSwapSourceIntertwiningOperator_eq` treats a lift of
the identity. It belongs to the centralizer, hence to the Levi. Invariance
under change of lift by the Levi reduces to `intertwiningOperator_one_self`.
Substitution into `blockSwapSourceGramTerm`, the vertical parameter formula
and `blockSwapContourWeight_eq_conj_coefficients` give
`blockSwapSourceGramTerm_one`. The factor depending on the compact variable
is the measure scalar times the conjugate of the diagonal inducing pairing.
The remaining factor depends only on the height profiles and spectral
coordinate. This derives the source analogue of the identity term in
`GeneralLinearResidualBlockSwapGramWeylShift` without identifying the source
with the swapped shape.
