# Character-height bounds from compact profiles

For the standard block parabolic of a cuspidal datum,
`CuspidalDatumProfileHeightBandStatement` asserts that every compact set of
projected profile coordinates gives a lower bound for each rational
parabolic character height on the norm-one group. The bound can depend on that
set and character. In particular a compactly supported profile is supported in
such a height band after composition with the projected height map.

`exists_cuspidalDatumCharacterHeightLinear` expresses any character height as a
fixed real linear functional of the block determinant heights. Restriction to
the standard Levi is bijective on rational characters. Transport the restricted
character to the scheme block Levi and expand it in `blockDeterminantBasis`.
The standard parabolic and Levi isomorphisms commute with the corresponding
inclusions, so the expansion pulls back to the block determinant characters
of the standard parabolic. Evaluating at the Iwasawa height gives the asserted
linear functional.

In `sum_cuspidalDatumHeight_normOne`, compact subgroup elements have determinant
norm one. Thus the parabolic factor of a norm-one element also has determinant
norm one. Its determinant is the product of those of the Levi blocks, so the
block heights sum to zero. The central projection therefore fixes the height
vector on the norm-one group. The linear functional is continuous and attains
a minimum on a nonempty compact set. For the empty set any lower bound suffices.
