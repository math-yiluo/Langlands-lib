# Completed ideals of principal stalks under automorphisms of the completion

Module `Hironaka.Resolution.Algebraic.MaximalContact.CompletionIdealMap`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`completionIdeal_eq_top_of_notMem_support` says that off the support of an ideal sheaf its extended ideal in the completed local ring is the unit ideal. `completionIdeal_eq_span_of_stalkIdeal_eq_span` identifies the completed ideal of a principal stalk ideal with the principal ideal of the image of its generator. These use the definition by extension of ideals along the completion map. `map_completionIdeal_eq_of_stalkIdeal_eq_span` says that if a ring map of the completion sends the image of one stalk generator to the image of another, it maps the corresponding completed ideals to each other. The map need not be an automorphism.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/CompletionIdealMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
