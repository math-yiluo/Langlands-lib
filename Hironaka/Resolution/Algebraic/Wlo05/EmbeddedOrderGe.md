# Clause (a) of Włodarczyk's Theorem 1.0.2: the modified run is a smooth blow-up sequence

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedOrderGe`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`isOrderGeSeq_bedAux` proves that the modified loop remains a smooth blowup sequence of order at least one for the original marked data over a characteristic-zero field. In the stopping branch the kept prefix is admissible. The remaining sequence is admissible for the larger isolated ideal by induction on the number of members; since the marked transform of the original ideal is contained in its colon, monotonicity allows the same sequence on the original transform. The sequence then concatenates with the prefix. The no-absorption branch is the mark-one run.

`isOrderGeSeq_BED` applies the result to the component ideals. `BED_center_smooth`, `BED_isSnc_totalTransformSeq`, and `BED_hasSncWith_center` supply the smooth centers and simple normal crossings properties of [Wlo05, Theorem 1.0.2 (a)]. Their displayed forms take an empty initial boundary, whereas the underlying sequence theorem does not.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedOrderGe.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
