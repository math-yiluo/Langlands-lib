# Tuning of ideals: the converse direction of Theorem 100

Module `Hironaka.Resolution.Algebraic.Kol07.Tuning`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For the controlled transform, `pow_markedTransform_le` gives `(I.markedTransform D m)^s ≤ (I^s).markedTransform D (m*s)`. Multiplying by the ms-th power of the exceptional ideal reduces the claim to the defining colon inequality. `markedTransform_pow` upgrades it to equality when the m-th exceptional power divides the inverse image of I, by cancellation of the invertible exceptional power. `pow_markedTransformSeq_le` propagates the inclusion for `I^s ≤ J` through any sequence. The order-≥m hypothesis supplies the needed divisibility at each stage for the equality in `markedTransformSeq_pow`.

On a scheme smooth of fixed relative dimension over a characteristic-zero field, `ord_pow` gives `ord(I^s) = s·ord(I)` for positive s, using multiplicativity of element order in the regular local stalks. Order is antitone in the ideal, so for s ≥ 1 `leOrdAlong_of_pow_le` deduces order at least m along a closed set from `I^s ≤ J` and order of J at least ms. Applying this stage by stage gives `tuning_mpr`, the direction of Kollár’s Theorem 100 that only needs `I^s ≤ J`: for s ≥ 1, a smooth blow-up sequence of order ≥ ms for `(X, J, ms, E)` is of order ≥ m for `(X, I, m, E)`. The other direction of Theorem 100 is not proved here.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Tuning.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
