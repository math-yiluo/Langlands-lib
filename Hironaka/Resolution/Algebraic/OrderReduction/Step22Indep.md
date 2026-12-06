# Step 2.3 of order reduction: independence of the hypersurface of maximal contact

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step22Indep`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, take two smooth static hypersurfaces of maximal contact for a triple of bounded dimension and maximum order at most the positive mark. The Step 2.1 prefix is independent of either hypersurface, so the Step 2.2 input triples have the same ambient and ideal, differing only in which transformed contact hypersurface is appended to the exceptional boundary.

At the mark the tuned ideal is MC-invariant and both appended families have normal crossings. `step22_etaleEquivSeq_of_two_H` compares the tuned outputs via étale equivalence, using smooth functoriality of boundary clearing on its class. `step22_indep` gives equality of the actual Step 2.2 sequences by independence of contact for the tuned boundary-clearing assignment. Below the mark both sequences are empty. `step2Seq_indep` prepends the common Step 2.1 sequence; `maxContactCase_indep` applies this after the initial tuning, with the same empty branch below the original mark.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step22Indep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
