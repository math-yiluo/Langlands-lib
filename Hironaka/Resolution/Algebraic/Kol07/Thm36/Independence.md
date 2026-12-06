# The resolution of an affine scheme without a chosen embedding

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Independence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme X over a characteristic-zero field k, `AdmissibleEmbedding k X TA emb` asks that `emb` be a closed immersion over k into the affine ambient scheme of TA, that TA have empty boundary index type, and that the embedding kernel equal TA.I. Smoothness of the ambient is already part of the triple.

`BR_affine' k X` chooses an admissible pair when one exists and takes its restricted, truncated sequence `BR_affine`; otherwise it takes `nil`. `BR_affine'_of_pos` and `BR_affine'_of_neg` expose these branches. The definition uses classical choice. This file does not prove either existence of the embedding or independence of the choice.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Independence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
