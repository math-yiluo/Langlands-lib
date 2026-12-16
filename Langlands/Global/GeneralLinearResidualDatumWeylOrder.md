# Recovery of the matching Weyl class from the target permutation

The target exponent uses `C.weylOrder hc i` to read source variables in
target order. For the opposite convention `C.weylSlot hc` sends the same
Weyl index to the permutation taking each source slot to its target slot.
This is an embedding. Its finite image `C.weylSlots hc` has the inverse
`C.indexOfSlot hc` on that image. The value of the latter off the image
is unspecified.

These facts follow from the character action in the standard parabolic
family. For a specified size-preserving block permutation,
`weylParameter_of_block_class` specializes
`weylParameter_datumBlockParameter_permute` along the equality of the
permuted shape and the original one. To recover a permutation from its
action on the contour, pair the transformed parameter with the coroot
height of each coordinate vector. The centred relation is preserved by the
size permutation. Thus `pairing_datumBlockParameter_corootHeight` reads
off the corresponding permuted exponent. Negative conjugation gives the
target exponent, which `target_centrePoint` also computes using `weylOrder`.
The two permutations coincide since the real centred vectors separate any
two distinct slots by `intervalCentreDirection_difference`.

In particular, `weylOrder_eq_chosen` identifies the ordering with the
permutation used for the target Laplace matrix. Applying the recovery to
`exists_datumBlockNormalizer` shows that the canonical lift of this ordering
represents the original Weyl class. Distinct indices give distinct classes
by the contour's matching equivalence. This proves injectivity, which is
preserved by inversion. The identity class gives an index, so the inverse
function on the finite image can be extended to all permutations.
