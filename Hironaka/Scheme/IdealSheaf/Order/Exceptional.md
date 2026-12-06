# The order along a smooth centre and the exceptional divisor

Module `Hironaka.Scheme.IdealSheaf.Order.Exceptional`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, let X be smooth of dimension n and Z a smooth center of dimension n−r, with 1 ≤ r ≤ n and generic point η of its support. Smoothness and that generic point make the center integral. If the order of I at η is at least m, then `le_pow_of_le_ord` gives I ≤ Zᵐ as ideal sheaves.

At a point of the center the stalk ideal of Z is prime, and `ordAlong_stalkIdeal_eq_ord_stalkIdeal` computes order along that prime by localization at the generic point. In adapted regular parameters the prime is a parameter ideal, so the generic-point test gives membership in its ordinary power by the symbolic-power comparison (`le_pow_of_le_ordAlong_of_eq_chartCenter`). The proof also treats dimension-zero stalks and points off the center separately.

The theorem `exceptionalDivisor_pow_dvd_comap_of_le_ord` pulls the power containment to the blow-up and uses invertibility of the exceptional ideal to turn it into divisibility: its m-th power divides the total transform of I. This gives a lower bound on exceptional multiplicity, not its sharpness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Exceptional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
