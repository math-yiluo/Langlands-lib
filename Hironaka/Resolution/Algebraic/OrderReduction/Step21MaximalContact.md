# Step 2.1 of order reduction: the hypersurfaces of maximal contact and normal crossings

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step21MaximalContact`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In characteristic zero with positive mark, let H be a smooth divisor of static maximal contact for I in the starting triple. `strictTransformSeq_le_center_step21` places every center of each Step 2.1 prefix scheme-theoretically in the current strict transform of H, by the maximal-contact theorem for exact-order sequences. `isSmoothDivisor_step21_H` and `isMaximalContact_step21_H` show that the final strict transform of H is again a smooth divisor of maximal contact for the final weak transform of I. `isRegular_component_append_step21` shows that each member of the final total boundary with H's transform appended is regular, by regularity of the SNC boundary members and of the smooth divisor. It does not assert that the entire appended family is SNC.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step21MaximalContact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
