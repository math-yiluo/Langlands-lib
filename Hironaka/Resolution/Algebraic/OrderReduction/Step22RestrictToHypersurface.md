# Step 2.2 of order reduction: restricting to the hypersurface of maximal contact

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step22RestrictToHypersurface`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a characteristic-zero triple and a smooth hypersurface H of static maximal contact at a positive mark m, `step22Triple` uses the end ambient and weak transform of Step 2.1. Its boundary consists of the exceptional subfamily with the transformed H appended. Normal crossings follow from the exceptional-family result using smoothness and center containment for the successive transforms of H. Kollár applies Lemma 102 to H + E with the whole transformed boundary and H first; here the transforms of the original members are left out, since they need not have normal crossings with the transform of H, and H comes last. `bdClass_step22Triple` puts the input in the boundary-clearing class with distinguished position at the end, the number of exceptional members.

`step22Functor` is the boundary-clearing assignment at this position after retuning when the maximum order equals m, and the empty sequence below m. `bdClass_tuned` and `retune_keeps_maxContact` justify the tuned class and continued contact at the new mark. `step22` applies that assignment. `step2Seq` concatenates Steps 2.1 and 2.2, and `maxContactCase` uses this composite after initial tuning at maximum order m and uses the empty sequence below it.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step22RestrictToHypersurface.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
