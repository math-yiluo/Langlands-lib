# Block-diagonal normalized operators on refined data

Module `Langlands.Representation.NormalizedIntertwining.BlockDiagonalRefinement`.

Let `B` be refined by `S`, with inner blocks `δ g`, real inner exponents `v g` and inner
permutations `σ g`. The products induced from the real inner exponents form blocks of `B`
(`refinedBlocks`). The induced representation of these blocks at the outer parameter `t` is
identified with the flattened induced representation at the parameters `t g + v g j`
(`refinementSourceEquiv`). This module shows that the value of the normalized operator of the
block-diagonal permutation, on that identification, is induced at the outer parameter from the
inner values at the real exponents (`blockDiagonal_value_refinedSource`).

## Declarations

- `twist_determinantComplexPower_zero`: twisting by `|det|^0` is the identity.
- `yEquiv`, `yEquiv_eval`: the product `twistedProductInduced D δ v` induced from real
  exponents is equivalent to `I(δ, v)` (`induced`), compatibly with evaluation.
- `determinantComplexPower_eq_one_of_mem_maximalCompact`: `|det|^z` is trivial on the maximal
  compact subgroup.
- `compactRestriction_centerShift_value`: a common shift `c` of all parameters does not change
  the value of a presentation on compact restrictions.
- `refinedBlocks`, `shiftedInner`, `permutedOffsets`: the products induced from the real inner
  exponents as blocks of `B`, the inner parameters `t g + v g j`, and the real inner exponents
  after the inner permutations.
- `innerShiftMap`: the shift of the inner exponents of `g` by `t g`, on inner functions.
- `coarseStages_symm_refinementSource_eval`: the refinement equivalence written in stages; the
  outer section of inner sections corresponding to a section of `I(Y, t)` has at every point
  the value obtained by shifting every inner function by `|det|^{t g}`. The proof evaluates at
  Levi elements of norm one and uses `stagesTensor_eq_of_eval_eq`.
- `compactRestriction_innerShiftMap`: on compact restrictions the shift by `|det|^{t g}` agrees
  with `yEquiv`.
- `refinedLocalValue`: the inner values at the real exponents, on the products induced from
  them.
- `coarseStages_centerShift_refinedSource`: induction in stages of the shifted inner values on
  the image of the refinement equivalence is the refinement equivalence of the induced inner
  values at the real exponents. Both sides are compared on compact restrictions.
- `blockDiagonal_value_refinedSource`: the main result, from
  `blockDiagonal_normalized_value_flat` and `coarseStages_centerShift_refinedSource`.
