# Reading the top packet derivative on Jordan blocks

`jacquetCriterion` proves `JacquetCriterionStatement`, the translation of the
positive-multiplicity case of AGIKMS, arXiv:2410.13504v3, Theorem C.4.3,
pp. 174–175. The input is the packet calculation and the identifications
specified in `JacquetSpectrum.Top` at every eligible marked label.

For a present block, `source_mem` chooses an occurrence in the finite source
family, and `value` identifies the generator value with the source pairing at
that occurrence. In `generator_sq` the component generator has order dividing
two, so any pairing value squares to one. The separate hypothesis on short
blocks handles lengths less than two. `vanishing_iff` uses `Top.none_iff` and
`Top.power_zero_iff` to read the two alternatives of
`JordanShortening.Exceptional` as conditions on the parameter support and the
source generator values.

By `Top.of_nonzero`, `target_of_deriv` shows that a nonzero derivative is a
specified target packet member. The image of the target index embedding
consists exactly of the occurrences left after discarding the marked ones at
length two. `lower_param` maps these occurrences to their shortened labels.
Induction on the source multiset in `shorten_map` proves the result equals
`lowerBlocks`, including the case of a collision. In `retained`, for each
retained occurrence, `Top.single_iff` pulls back the target character, and
`Respects.quotient_gen` identifies the image of the source generator. Taking a
marked occurrence above length two gives the lowered value. Taking any other
occurrence gives its original value.
