# The ideals and divisors induced along a blow-up sequence

Module `Hironaka.Scheme.BlowUpSequence.InducedData`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`weakTransformSeq_succ`, `markedTransformSeq_succ`, and `totalTransformSeq_succ` describe advancement by one step using `step` and `exceptionalAt`, respectively by weak transform, marked (controlled) transform at the fixed mark, and total transform of the ordered boundary family. For the latter, old members are strictly transformed and the exceptional ideal is appended as the last member. The marked transform is the colon ideal `(π^* I : F^m)` (`markedTransform_eq_colon`); `pow_mul_markedTransform` gives `F^m · π_*^{-1}(I, m) = π^* I` when `F^m` divides `π^* I`, and `eq_markedTransform_of_pow_mul_eq` uses the invertible exceptional ideal to characterize the quotient.

`isOrderSeq_cons_iff` and `isOrderGeSeq_cons_iff` split each order condition into the first center and the order sequence for the transformed data on the tail.

`isNonzeroEverywhere_iff_irreducibleComponents` says that an ideal has nonzero stalks everywhere iff it is nonzero at the generic point of every irreducible component. For `f` smooth and a center smooth over `k`, the weak transform and the marked transform keep this property (`isNonzeroEverywhere_weakTransform`, `isNonzeroEverywhere_markedTransform`; the order hypothesis of the latter is not used in its proof). Over a perfect field, if `f` is smooth of relative dimension `n` and all centers are smooth, every stage map composed with `f` is smooth of relative dimension `n` (`IsSmooth.smoothOfRelativeDimension_stageMap`). In characteristic zero, along a sequence of order `m` (respectively `≥ m`) starting from an ideal that is nonzero everywhere, all induced ideals stay nonzero everywhere, and for `m ≥ 1` no center contains an irreducible component of its stage (`not_component_subset_center`): at the generic point of a component the induced ideal is nonzero, so its order there is `0 < m`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/InducedData.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
