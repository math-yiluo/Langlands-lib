# The original components inside the total transform

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Bookkeeping`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BlowUpSequence.originalIdx_injective` distinguishes the indices of the original boundary members at every stage of a blow-up sequence. The proof inducts through the injective inclusion into the left summand of the next boundary index type.

`BlowUpSequence.component_originalIdx` identifies the member of the total transform at that index with the iterated strict transform of the original ideal. The recursion uses the definition of the left summand of a one-step total transform. Injectivity is on indices, not on ideal sheaves or their supports.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/Bookkeeping.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
