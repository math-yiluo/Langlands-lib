# Values of normalized operators of block-diagonal permutations

Module `Langlands.Representation.NormalizedIntertwining.BlockDiagonalValue`.

Let `B` be a block shape refined by `S`, with blocks `δ g` of the inner shapes and inner
permutations `σ g`. The block-diagonal permutation permutes the inner blocks of each group `g`
by `σ g`. This module computes the value of its normalized operator at a point where every
inner normalized operator is holomorphic: it is the inner values induced in stages.

## Declarations

- `stagesOperator`: from inner maps at the inner parameters of `t`, the operator on the
  flattened induced representation obtained by inducing them in stages (transported along the
  refinement equivalences of source and target).
- `stagesNumerator_eq_stagesOperator`, `stagesOperator_smul`: the numerator of the family in
  stages is the operator in stages of the inner numerators, and the operator in stages is
  linear in scalar multiples of the inner maps.
- `stagesFamily_value`: the value of the family in stages at a regular point is the operator
  in stages of the inner values. The denominator of the family in stages is the product of the
  inner denominators (`stagesFamily_denAt`), so the value is obtained by dividing out each
  inner denominator.
- `stagesOperator_flat`: at a flattened parameter the operator in stages is induction in stages
  of the inner maps, without casts of parameters.
- `blockDiagonal_normalized_value`: let every `N(σ g, δ g, ·)` be holomorphic at the inner
  parameters of `t`. Then every value at `t` of the normalized operator of the block-diagonal
  permutation is the operator in stages of the inner values. Proof: the family in stages is a
  normalized presentation (`isNormalizedPresentation_stagesFamily`), and two normalized
  presentations have the same values where both are regular
  (`normalizedPresentation_cross_eq`).
- `blockDiagonal_normalized_value_flat`: the same at a flattened parameter, applied to a
  section built in stages.
