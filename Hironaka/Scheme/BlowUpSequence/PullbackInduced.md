# The induced data of a blow-up sequence under a smooth pullback

Module `Hironaka.Scheme.BlowUpSequence.PullbackInduced`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The exceptional ideal commutes with inverse image along the induced blow-up map for any h (`exceptionalDivisor_comap`). So does the marked transform if the requisite power of the original exceptional ideal divides the total transform (`markedTransform_comap_blowUpMap_of_pow_dvd`). For flat h, `colon_comap_of_flat` and `saturate_comap_of_flat` commute colon and saturation with base change for an invertible divisor ideal: on stalks the ideal has one regular generator and flatness preserves the relevant kernel. This gives `strictTransformSeq_pullback` for ideals and `totalTransformSeq_pullback` for divisor families, by induction. Flat pullback also keeps an ideal nonzero on every component (`isNonzeroEverywhere_comap_of_flat`).

For smooth h, generic points of pulled-back centers map to generic points of the original centers by flat going-down, and the order of the extended ideal is unchanged there. Over a characteristic-zero field, `IsOrderSeq.weakTransformSeq_pullback_of_equidim` uses exact center order and fixed smooth dimensions of the two ambient structure maps to identify weak transforms with marked transforms as needed and compare corresponding stages. Its fixed-relative-dimension variant supplies the dimension of the composite by addition. `IsOrderSeq.inducedTriple_pullback_of_equidim` gives both transform equalities at the final stage.

For a sequence of order at least m, `IsOrderGeSeq.markedTransformSeq_comap_pullbackStageHom` compares marked transforms even for arbitrary h: the original order condition gives exceptional divisibility at every step, so the one-step identities iterate. This equality of transforms does not itself assert smoothness or admissibility of the pulled-back sequence. `IsOrderGeSeq.markedTransformSeq_pullback_of_smooth` is the same statement and, despite its name, assumes nothing on h; `IsOrderGeSeq.markedTransformSeq_pullback` is the special case with h smooth of fixed relative dimension.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/PullbackInduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
