# The round parameters under smooth surjective pull-back

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Parameters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth surjection h, `maxOrd_comap_of_surjective` shows that pulling back an ideal preserves its maximal order, and `maxOrdAlong_comap_preimage_of_surjective` gives the analogous equality on the preimage of any set of points. Smoothness preserves the order at a point relative to its image; surjectivity ensures that each original point participates in the supremum.

For marked triples over a characteristic-zero field with the specified pullback data along h, `roundOrder_of_isPullbackOf` preserves the Step-1 parameter, the maximal order of the nonmonomial factor converted to a natural number. `sepOrder_of_isPullbackOf` preserves the Step-2 parameter, since the nonmonomial factor pulls back and the order-≥m locus is the preimage of the original locus under the common mark m.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Parameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
