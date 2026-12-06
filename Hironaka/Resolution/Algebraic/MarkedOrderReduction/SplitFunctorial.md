# The monomial split, IV: smooth pull-back and change of fields

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SplitFunctorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let p be flat into the ambient of a triple T, with Noetherian source and simple-normal-crossings pulled-back boundary. `monomialPart_comap_of_flat` identifies the monomial part formed after pulling back the ideal and boundary with the inverse image of the original monomial part. At a point, each boundary member contributes only its local component if present. Flatness sends its generic point to the corresponding generic point below; the boundary ideals are maximal at those generic stalks, which gives equality of the exponents.

If the source is also smooth over a field and both fields have characteristic zero, `nonmonomialPart_comap_of_flat` proves the analogous equality for the nonmonomial part. The pulled-back factorization has the correct monomial factor and the pulled-back nonmonomial factor still has order zero at every boundary generic point, so uniqueness gives the equality.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SplitFunctorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
