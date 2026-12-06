# The order of the transform at every point of the fibre of the chart

Module `Hironaka.Algebra.Local.ChartFibre`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be regular local and let x generate its maximal ideal with length equal to dim R. If f belongs to the m-th power of the chart center ideal and has order exactly m, its mark-m transform has order ≤ m after localization at any chart prime 𝔮 lying over the maximal ideal of R (`IsLocalRing.ordElem_algebraMap_transformElem_le`). This is not restricted to residue-field-rational points.

The fibre is identified with a polynomial ring over the residue field. The transformed element maps to a nonzero polynomial of total degree at most m, and the corresponding local homomorphism cannot decrease order. The polynomial's order at the image prime is bounded by its total degree. Choosing an element of order m in an ideal I of order m proves the same bound for its transformed ideal, provided I is contained in the m-th center power (`IsLocalRing.ord_map_transformIdeal_le_of_le_comap`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/ChartFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
