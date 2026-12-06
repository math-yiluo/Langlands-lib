# The maximal-contact case of order reduction under an arbitrary smooth morphism

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step2EraseEmpty`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`step22Erased` compares the Step 2.2 triple on the last stage of an erased pulled-back Step 2.1 prefix with the exact pullback of the target triple. Its boundary retains the exceptional members from the unerased prefix and the appended contact transform. The stage isomorphism and last-stage lift give the smooth comparison, and the actual Step 2.2 boundary embeds in this one with only unit ideals left out; the distinguished hypersurface matches. This allows smooth compatibility of the tuned boundary-clearing assignment to be combined with its indifference to boundary erasure.

`step2Seq_eraseEmpty_pullback` assembles the comparison of the two rounds for exact smooth pullback of characteristic-zero triples and a contact hypersurface whose pullback is smooth and of maximal contact. `maxContactCase_eraseEmpty_pullback` gives the same result after initial tuning, assuming indifference at every boundary-clearing mark. If both orders equal m, tuning preserves the comparison. If the pullback has order below m but the original does not, the tuned pullback lies below the tuned mark, so the erased exact-order sequence is empty. Below m on both sides the construction is already empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step2EraseEmpty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
