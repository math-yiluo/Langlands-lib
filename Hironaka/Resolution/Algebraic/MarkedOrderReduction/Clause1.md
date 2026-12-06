# Clause (1) of marked order reduction: the final maximal order is below the mark

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Clause1`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`step3Seq_isOrderGeSeq_monomialPart` gives the order-≥m condition for the third step with the monomial factor M(I) in place of I. It is the geometric realization theorem applied with the boundary exponents at the component generic points. If the separation order is zero, `center_step3Seq_disjoint` shows that all these centers avoid the inverse image of the support of the nonmonomial factor N(I). Indeed, the order of M(I) is bounded by that of I, which there is below m, and the argument propagates through the centers of the order-≥m sequence.

For a characteristic-zero marked triple in `BMOClass n m` with separation order zero, `maxOrd_markedTransformSeq_step3Seq_lt` then proves that the final marked transform of I has maximum order below m. Over the support of N(I) the order is unchanged because the centers are disjoint from it. Away from that support the stalk ideals of I and M(I) agree, so the monomial bound applies. The pointwise inequalities bound the supremum by m − 1. `Hironaka.BMO.maxOrd_lt` transfers the result to the concatenated assignment using the zero separation order at the end of Step 2.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Clause1.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
