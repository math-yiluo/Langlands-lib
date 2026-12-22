# Products of blocks on a Levi interval

For the partition in Halleck-Dubé, Lemma 16.14, equation (16.2.2), the
integrals on both parts must also be usable as inputs to a further
splitting. This module derives closure under products from descent on
the top arrangement and the finite root geometry of all its faces.

`HeightBlock.product` pairs classes, takes product measures, multiplies
densities and adds heights. Its value is `HeightBlock.total`. On a face
it gives the total of the two restricted blocks. The product is admissible
for a root set and Levi space if both factors are admissible. Indeed,
positivity is additive where the product density is nonzero. Integrability
on each face follows from `total_integrable` for the two restrictions.

`LeviBlock` records an admissible height block and the common values of
its face integrals for a top row. Its top value is the full integral by
the empty face identity. `HasRows` requires the Levi roots of every face
to realize the corresponding lower interval of flats.

Under this condition `product_face` applies the splitting formula to the
restricted blocks, whose descents follow from the top descents. In detail,
`LeviRootRow.total_eq_sum` uses the transverse splitting faces, reindexes
by the Levi flats and substitutes the two descended values at pairs
with nonzero determinant. The result depends only on the Levi index.
`LeviBlock.product` uses a face integral at each index and this argument
proves its descent. `product_value` expresses that integral as the double
sum with coefficients `LeviSpaces.d`, including the zero terms.
