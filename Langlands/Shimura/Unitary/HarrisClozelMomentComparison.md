# Comparison of trace sums with a multiplier depending on the support

`MomentComparison` says that for every product of local tests on a fixed finite
set, both weighted sums of character values converge and the first is $c$ times
the second. Here the local test spaces need only be monoids, and the sums use
`HasSum` over the index types of the two families.

`exists_common_moment_multiplier` assumes such a comparison for each finite set
with some nonzero multiplier depending on the set. It gives a single nonzero
multiplier valid for all finite sets. Under the uniform bounds for each test
and the common conjugation condition of `monoidFibreComparison`,
`exists_matching_summand` then treats a nonzero coefficient on the first side
whose character family occurs at no other index of nonzero coefficient on that
side. Some index with nonzero coefficient on the second side has this same
character family.

## Origin and proof

The support dependence arises when applying a trace identity at successively
larger finite sets of places. Padding a product by unit elements shows that any
multiplier valid on a larger set works on a smaller set. If all second sums
vanish, one can take the multiplier to be one. Otherwise, fix a product with
nonzero second sum. Comparing on the union of its support and any other finite
set determines the multiplier by uniqueness of the two sums and cancellation.

On the selected fibre the first sum reduces to one nonzero term.
`monoidFibreComparison` applied after multiplying the second coefficients by
the common multiplier gives the same sum on the second fibre. If every second
coefficient there were zero, the sum would vanish.
