# The first-centre index along a flat surjection

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.FlatTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`comap_le_comap_iff_of_flat_surjective` reflects ideal inclusion along a flat surjection. Since centers and strict transforms commute with flat pullback, and the induced stage maps are again flat and surjective, `centerContains_pullback_iff_of_flat_surjective` preserves the containment predicate at every center. `firstCenterIndex_pullback_of_flat_surjective` preserves its minimum, including the default by equality of lengths. No integrality of the ideal subscheme is needed.

For characteristic-zero triples, `BR_affine_eq_of_BP_eq_pullback_of_flat` gives equality of the restricted prefixes when their ambient principalization sequences and ideals are related by such pullback. Truncation commutes with pullback and pulling back twice is pulling back along the composite. `flat_of_isBaseChangeOf` and `surjective_of_isBaseChangeOf` verify the two map conditions for a triple’s extension of ground field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/FlatTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
