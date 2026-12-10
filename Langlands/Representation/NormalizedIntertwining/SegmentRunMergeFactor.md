# The numerator of a block-diagonal reversal along an affine parameter family

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunMergeFactor`.

Let `P` be a full normalized presentation of a block-diagonal permutation, regular at one point
of the refined parameters `refinedParameter B S v (μ s)` of an affine family `μ`. Then at every
such point the numerator of `P` is its denominator times the embedding of the induced images of
the inner values after the induced quotient maps (`blockDiagonal_num_localImage`). This is the
factorization used by the merge move of the surjectivity argument of MW §I.8, Lemma (ii).

## Declarations

- `compactRestriction_inducedCast`: the compact restriction of a cast section is the cast of
  its compact restriction.
- `reversalQuot`, `reversalEmb` (with `reversalQuotChart`, `reversalEmbChart`,
  `compactRestriction_reversalQuot`, `compactRestriction_reversalEmb`): the inverse of the
  refinement equivalence followed by the induced quotient maps onto the images of the inner
  values, and the embedding of the induced images into the target of the block-diagonal
  permutation, each realized by one map of compact charts.
- `reversalQuot_surjective`, `reversalEmb_injective`, `reversalEmb_heq`,
  `reversalEmb_heq_apply`.
- `isEntire_continuous''`: an entire function of the parameter composed with an affine map is
  continuous.
- `RationalFamily.num_eq_denAt_smul_value`: at a regular point the numerator is the denominator
  times the value.
- `blockDiagonal_num_localImage_of_regular`: where `P` is regular, its numerator is the
  denominator times the embedding of the images after the quotient maps
  (`blockDiagonal_value_localImage`).
- `blockDiagonal_num_localImage`: the same at every point of the affine family. Both sides are
  entire in `s` on compact restrictions, they agree on the dense open set where `P` is regular,
  hence everywhere.
- `blockDiagonal_affineRestrict_num`: the factorization `num = den • reversalEmb ∘ reversalQuot`
  of the affine restriction of `P`.
- `exists_blockDiagonal_regular`: a full normalized presentation of a block-diagonal
  permutation regular at the refined parameters of any outer parameter, from presentations of
  the inner permutations regular at the inner offsets: `blockDiagonalHolomorphy`, with the inner
  presentations shifted by the outer parameter (`RationalFamily.centerShift`).
