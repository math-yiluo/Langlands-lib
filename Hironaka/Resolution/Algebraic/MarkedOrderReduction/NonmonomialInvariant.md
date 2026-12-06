# Two marked ideals with the same nonmonomial part keep it along a common sequence

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.NonmonomialInvariant`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a marked triple T over a characteristic-zero field, take an everywhere nonzero ideal J with the same nonmonomial factor as T.I relative to the initial boundary. Suppose the same smooth blow-up sequence satisfies the order-≥T.m condition for T.I and the order-≥s condition for J. `nonmonomialPart_markedTransformSeq_eq_of_isOrderGeSeq` then identifies the nonmonomial factors of the two final marked transforms, taken relative to the same final ordered boundary. It does not identify the full transforms or marks.

The proof inducts on the length. For the first center it applies `nonmonomialPart_markedTransform` to each marked ideal. It gives N(π⁻¹_*(I, m)) = N(π^* N(I)) and N(π⁻¹_*(J, s)) = N(π^* N(J)), nonmonomial parts taken relative to the total transform of the boundary, so the common N(I) = N(J) makes the two new factors equal. The transformed J remains everywhere nonzero, and the two inherited order conditions permit induction on the tail.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/NonmonomialInvariant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
