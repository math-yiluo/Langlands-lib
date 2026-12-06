# The disjoined triple `(X', π^* I, E^0 + E^1 + ⋯ + E^{k-1})`

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Triple`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth scheme over a perfect field with SNC boundary E, `disjoinedFamily_isSnc` proves that the final boundary of `disjoinSeq E` is still SNC after replacing the final strict transforms of the original members by their product as one member. Collapse is allowed because those transforms have disjoint supports. `disjoinedFamily_component_bot` identifies the product, `disjoinedFamily_component_coe` identifies the uncollapsed exceptional transform members, and `card_disjoinedFamily` counts one member plus the number of steps. The first member is a smooth divisor by `isSmoothDivisor_disjoinedFamily_bot`.

The sequence preserves smooth relative dimension; `isNonzeroEverywhere_comap_composite_disjoinSeq` also preserves nonvanishing of the pulled-back ideal on each component. In characteristic zero `disjoinedTriple` packages the last scheme, the inverse image of the original ideal and the collapsed SNC family. Finite type and separatedness follow by properness of the composite.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/Triple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
