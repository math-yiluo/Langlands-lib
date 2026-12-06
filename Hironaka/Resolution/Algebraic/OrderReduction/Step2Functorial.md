# Step 2.3 of order reduction: functoriality of Step 2 and of the maximal-contact case

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step2Functorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For the characteristic-zero Step 2 data, `isPullbackOf_step22TripleOfSeq` and `isBaseChangeOf_step22TripleOfSeq` compare the Step 2.2 triples at the last-stage lift. Weak transforms, exceptional subfamilies and the strict transform of the contact divisor pull back, giving the comparison of the assembled boundary with its distinguished final member.

`step2Seq_pullback_of_surjective` and `step2Seq_baseChange` combine exact pullback of the Step 2.1 prefix with compatibility of the retuned boundary clearing in Step 2.2. The two sides have the relevant dimension and order bounds, and the pulled-back hypersurface is supplied as smooth and of maximal contact. The maximum order is preserved by smooth surjection or field change, so both sides take the same tuned or empty branch. `maxContactCase_pullback_of_surjective` and `maxContactCase_baseChange` apply the comparison after the initial retuning. No blow-ups are deleted in these results.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step2Functorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
