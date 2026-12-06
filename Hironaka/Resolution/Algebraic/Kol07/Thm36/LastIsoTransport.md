# Transport of the end-result clauses along an isomorphism of last stages

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.LastIsoTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`eraseEmptyLastIso` identifies the last scheme after erasing empty blow-ups with the original last scheme, compatibly with both composites to the base. For any isomorphism of final schemes with this compatibility, `smooth_composite_of_lastIso` transports smoothness over a further base and `isIso_composite_restrict_of_lastIso` transports being an isomorphism over a specified open of the base.

Over a characteristic-zero field with smooth final scheme, `exists_isSnc_support_eq_preimage_of_lastIso` transports an SNC family supported exactly over a prescribed subset. It pulls back the family under the final-stage isomorphism and uses the equality of composites to compare supports. The three `…of_eraseEmpty_eq` lemmas apply the transports through the common erased sequence; these are statements about final schemes, not equality of un-erased sequences.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/LastIsoTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
