# The exceptional order of the total transform is `ord_Z I`

Module `Hironaka.Scheme.IdealSheaf.Order.ExceptionalOrder`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of dimension n over a characteristic-zero field and Z a smooth center of dimension n−r with 1 ≤ r ≤ n and generic point η of its support. At η the ideal of Z is the maximal ideal. The positive codimension makes the ambient stalk have positive dimension, by comparing the smooth dimension formulas and the common residue field.

Let F be the exceptional ideal on the blow-up. If the order of I at η is exactly m, `not_pow_succ_dvd_comap` excludes divisibility of the total transform by Fᵐ⁺¹. The proof pulls back to the blow-up of the local ring at η and uses the calculation for the exceptional order of a blow-up of its maximal ideal in regular-parameter charts. The lower divisibility bound gives `exceptionalOrderAlong_eq_ord` for finite order. Thus `weakTransformAlong_eq` identifies the weak transform with the controlled transform of mark m at exact order m.

For any mark m at most the order at η, `pow_mul_controlledTransformAlong` recovers the total transform by multiplying the controlled transform by Fᵐ. Moreover `pow_dvd_controlledTransformAlong_iff` tests whether Fᶜ divides that controlled transform by the inequality c+m ≤ ord at η. The latter does not require finite order; the equality with the natural-valued exceptional order does.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/ExceptionalOrder.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
