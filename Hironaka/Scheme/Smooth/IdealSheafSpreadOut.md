# From formal to Zariski-local equality of ideal sheaves

Module `Hironaka.Scheme.Smooth.IdealSheafSpreadOut`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a locally Noetherian scheme W, `stalkIdeal_eq_of_map_adicCompletion_eq` recovers equality of two stalk ideals from equality of their extensions to the maximal-ideal completion. Faithful flatness of completion contracts each extended ideal to the original. The lemma `exists_comap_eq_of_stalkIdeal_eq` then spreads that equality to an open neighborhood: on an affine open around the point the ideals agree after localization at its prime, and finite generation lets one invert a single denominator to get equality. Their sheaves consequently agree after restriction there. The theorem `exists_comap_eq_of_map_adicCompletion_eq` composes the two steps; it gives local equality near the chosen point, not global equality.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/IdealSheafSpreadOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
