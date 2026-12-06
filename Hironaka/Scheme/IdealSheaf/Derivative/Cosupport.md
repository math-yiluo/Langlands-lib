# The cosupport transfer `{ord_x I ≥ m} = V(D^{m−1} I)`

Module `Hironaka.Scheme.IdealSheaf.Derivative.Cosupport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of fixed relative dimension over a characteristic-zero field. For natural numbers r < m, `le_ord_iff_le_ord_derivativeIter` identifies order of I at x at least m with order of its r-fold derivative ideal at x at least m−r. The proof passes to the stalk, where the ideal of the iterated derivative is the iterated derivative ideal, where ⟹ follows from the Leibniz rule (`derivativeIter_le_pow`) and ⟸ from coordinates on the stalk with k-linear derivations and the local cosupport lemma `le_maximalIdeal_pow_iff_Dpow_le`. For m ≥ 1, `le_ord_iff_mem_support_derivativeIter` takes r = m−1: the order-at-least-m locus is the support of the (m−1)-fold derivative ideal, since order at least one means that its stalk ideal is proper.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/Cosupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
