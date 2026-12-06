# The round parameters of Steps 1 and 2 under a change of fields

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.BaseChangeParameters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a field extension from a characteristic-zero field and a base-changed triple with projection p, `ord_comap_of_isBaseChangeOf` identifies the order of a pulled-back ideal at y with the order of the original ideal at p(y). `maxOrd_comap_of_isBaseChangeOf` gives equality of the maxima on the whole schemes; `maxOrdAlong_comap_preimage_of_isBaseChangeOf` gives it along the preimage of any set. The latter follows from pointwise equality and surjectivity of p.

For marked triples with compatible base-change data, `roundOrder_of_isBaseChangeOf` preserves the round parameter by pulling back the nonmonomial factor. `sepOrder_of_isBaseChangeOf` preserves the separation parameter by additionally identifying the locus of order at least the common mark with the preimage of the old locus.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/BaseChangeParameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
