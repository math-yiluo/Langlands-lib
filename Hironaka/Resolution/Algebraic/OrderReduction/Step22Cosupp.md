# Step 2.2 of order reduction: the cosupport is emptied

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step22Cosupp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For the characteristic-zero Step 2.2 construction with a positive mark m and smooth contact divisor H, `disjoint_cosupp_step22` proves that the order-≥m locus of the final weak transform avoids the final strict transform of H. If the order before the round equals m, boundary clearing supplies the disjointness for the tuned ideal, and the comparison of weak-transform thresholds gives it at m for the original ideal. If the order was already below m, the round is empty.

`isMaximalContact_step22_H` gives static contact for that same transformed hypersurface and ideal by propagation along the exact-order sequence. Hence `cosupp_step22_subset_H` puts the cosupport inside the hypersurface's support. The disjointness makes the cosupport empty, yielding `maxOrd_step22_lt`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step22Cosupp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
