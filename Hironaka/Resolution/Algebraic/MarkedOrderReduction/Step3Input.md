# Step 3 of marked order reduction: the geometric monomial step on a marked triple

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Step3Input`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`labelIso` enumerates the members of a divisor family in their prescribed order. On a Noetherian space `componentsEquiv` gives a separate finite enumeration of all pairs consisting of a member and one of its irreducible components. `step3Family` uses these enumerations for a marked triple, with the order of the ideal at each component's generic point as exponent. `monomial_exponentAt_step3Family` identifies its monomial ideal with M(I).

For a characteristic-zero marked triple in `BMOClass n m`, `step3Seq` realizes the combinatorial run on this family as blow-ups. The normal-crossings family and the class hypotheses (m ≥ 1, dimension ≤ n) give validity (`step3Family_isValid`). The realization theorem produces an order-≥m sequence for M(I) without empty centers (`step3Seq_noEmptyCenters`), and I ⊆ M(I), from I = M(I)·N(I), transfers the same order bound at the centers to I (`step3Seq_isOrderGeSeq`). `step3Seq_maxOrd_lt` bounds the final marked transform of M(I) strictly below m; this statement does not bound the final transform of I.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Step3Input.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
