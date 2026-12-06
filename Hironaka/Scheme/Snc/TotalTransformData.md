# The shape of the total transform at a point of the exceptional divisor

Module `Hironaka.Scheme.Snc.TotalTransformData`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The predicate `TotalTransformData F T` on a local ring S and ideals F, T i records the shape of the total transform at a point x′ of the exceptional divisor in Hauser's chart computation (the proof of [Hau14, Proposition 5.3]): S is regular with a regular system of parameters z, F = (z_j), and each T i is (z_{a i} z_j) or (z_{a i}) with a i ≠ j, or (z_j), or (1); indices a i different from j belong to distinct i. `TotalTransformData.of_ringEquiv` pulls the predicate back along a ring isomorphism e : S ≃ S′ carrying F and the T i to the corresponding ideals of S′.

The saturations ⋃_k (T : F^k) are computed for a ≠ j: (z_a z_j) : z_j^∞ = (z_a) (`iSup_colon_pow_span_singleton_mul`, [Hau14, Proposition 5.4 (7)]) and (z_a) : z_j^∞ = (z_a) (`iSup_colon_pow_span_singleton_of_ne`). Both use that (z_a) is prime and does not contain z_j (`notMem_span_singleton_of_ne`): from z_a z_j ∣ r z_j^k, primality gives z_a ∣ r. For any ring, (g) : g^∞ = (1) (`iSup_colon_pow_span_singleton_self`, [Hau14, Definition 6.2]) and the saturation of (1) is (1) (`iSup_colon_pow_top`). `TotalTransformData.iSup_colon_eq` assembles these: each saturation of T i by F is (z_{a i}) with a i ≠ j, or (1), with the same parameters and index assignment.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/TotalTransformData.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
