# Marked order reduction as data

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Theorem107`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Given `BOData n d` for all d, assume the ordinary order-reduction assignments over every characteristic-zero field are indifferent to empty boundary members. `Hironaka.BMO.data` constructs `BMOData n m` for the class of marked triples of positive mark m and smooth relative dimension at most n. It packages the assembled three-step sequence, whose final marked ideal has maximum order below m, with its smooth pullback and field-change laws and indifference to empty boundary members. Each field of the package is supplied by the corresponding theorem about the assembled assignment. `exists_data` states existence with the sequence assignment identified over each field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Theorem107.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
