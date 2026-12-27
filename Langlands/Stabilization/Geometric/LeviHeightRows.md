# Finite orbital rows on the central height domain

For row versions of the products in Arthur, *A stable trace formula III*,
§3, pp. 39–40, (3.11)–(3.12′), one must account for every ordinary term
of each row when restricting the functions. This module treats arbitrary
finite local rows on the measured orbital families of `LeviMeasuredPlaces`.

At a tuple $y$ of local row indices, the tensor row has support in
$$
 S(y)=\prod_i \operatorname{supp} d_i(y_i).
$$
`RowInDomain` requires every tuple in $S(y)$ to be a height-domain
argument. `HeightRowIndex` keeps exactly these rows, including the case
of empty support. On the retained rows `heightTensorRows` sums over
$S(y)$, assigning each term the coefficient $\prod_i d_i(y_i)(q_i)$
and evaluating at the corresponding `HeightIndex`.

`heightTensorRows_apply` forgets the proofs of membership in the finite
support and compares this sum with the full tensor row. The equality of
ordinary orbital integrals under restriction then proves equality of
row values. Thus restriction descends to `restrictRowClasses` on the
row quotients. Taking rows and restricting commute on representatives
and hence on classes. As both the ordinary restriction and the map to
the row quotient are surjective, so is this new restriction.

The result concerns the quotient of the image of restriction as in
`LeviHeightRestriction`. Identifying particular rows with stable
classes requires additional information about their supports and
normalizations.
