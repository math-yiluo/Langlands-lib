# The image vector of the opposite intertwiner

For a Harish-Chandra vector `x` of the normalized induction from open-chamber Langlands
data, the compact values `f_x = oppositeValue x` (module `TemperedOppositeValues`) are
continuous and `K ∩ M`-covariant, so they are the compact picture of a vector of the
normalized induction from the opposite parabolic pair.

## Contents

- `oppositeValueCM x`: `f_x` as an element of `C(K, σ.Space)`.
- `oppositeVector x`: the vector `P.opposite.compactPictureVector ν h` of
  `P.opposite.normalizedInductionSpace σ ν` determined by `f_x`, where
  `h : P.opposite.IsCompactCovariant σ (oppositeValueCM x)` is
  `isCompactCovariant_oppositeValue` (from `oppositeValue_mul`; `K ∩ M` is the same group
  for `P` and `P.opposite`). The definition takes the value `0` when covariance fails, which
  under the hypotheses of the module never happens (`oppositeVector_eq`).
- `coe_oppositeVector`: the class of `oppositeVector x` in `L²(K, σ.Space)` is that of `f_x`.
- `oppositeVector_add`, `oppositeVector_smul`, `oppositeVectorLinear`: linearity in `x`,
  from `oppositeValue_add` and `oppositeValue_smul`.
- `action_oppositeVector`: `k · oppositeVector x = oppositeVector (k · x)` for `k ∈ K`, from
  `normalizedInductionRep_compactPictureVector` (the action of `k` on a compact-picture vector
  is left translation on `K`) and `oppositeValue_kAction`.
- `oppositeVector_mem_kFiniteVectors`: the `K`-orbit of `oppositeVector x` spans a subspace
  of the image of the finite-dimensional space `orbitSpan x` under the linear map
  `oppositeVectorLinear`, so `oppositeVector x` is `K`-finite.
- `oppositeVector_mem_harishChandraSpace`: the normalized induction from `P.opposite` of the
  irreducible unitary representation `σ` is admissible
  (`ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible`, module
  `InductionFrobenius`), so its Harish-Chandra space is the space of `K`-finite vectors
  (`harishChandraSpace_eq_kFiniteVectors`) and contains `oppositeVector x`.
- `apply_compact_of_embed_eq`: a smooth vector `F'` of the opposite induction whose class
  is `oppositeVector x` satisfies `F'(k) = f_x(k)` for all `k ∈ K` (continuous functions
  on `K` equal in `L²` for Haar measure are equal).

This is the step of Wallach, *Real Reductive Groups I* (1988), §5.3.3, printed p. 146, in
which the intertwining integral is shown to define a vector of the induced representation
from the opposite parabolic subgroup, and that the resulting map is a `K`-module map into
the `K`-finite vectors.
