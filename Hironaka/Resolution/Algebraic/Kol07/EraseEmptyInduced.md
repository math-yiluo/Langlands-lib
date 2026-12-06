# The induced data of an erased sequence

Module `Hironaka.Resolution.Algebraic.Kol07.EraseEmptyInduced`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.eraseEmptyLastHom_comp_composite` shows that the comparison of last stages after deleting empty blow-ups lies over the original scheme, and `isIso_eraseEmptyLastHom` proves it is an isomorphism (registered as instances, with `IsOpenImmersion`; `Hironaka.BMO.smooth_eraseEmptyLastHom'` states that it is smooth). Induction peels off a shared nonempty first blow-up, or transports the remaining sequence along the inverse of the trivial first blow-up if the first centre is empty.

`strictTransformSeq_eraseEmpty_last` identifies the final strict transform of any ideal in the erased sequence with the pullback of the original final strict transform along this comparison. The weak and marked analogues, `weakTransformSeq_eraseEmpty_last` and `markedTransformSeq_eraseEmpty_last`, apply on a scheme smooth of fixed relative dimension over a characteristic-zero field. The weak comparison assumes an exact-order sequence; the marked one assumes order at least the mark. Each proof inducts on the sequence: along a blow-up whose centre is the unit ideal the transform is the inverse image along the blow-up map, and the transform along the rest of the sequence commutes with pullback along the inverse of that isomorphism. See [Kol07, 32 and Definition 66].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/EraseEmptyInduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
