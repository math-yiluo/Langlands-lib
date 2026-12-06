# Hypersurfaces of maximal contact: the definitions

Module `Hironaka.Resolution.Algebraic.MaximalContact.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MC f I m` is the derivative ideal D^(m−1)(I), where the subtraction is on natural numbers, so `MC f I 0` and `MC f I 1` both equal I. `IsMaximalContact` is the inclusion of the ideal H into this derivative ideal. `IsDynamicMaximalContact` asserts that on every open restriction, every center of a smooth exact-order-m sequence with empty boundary is contained in the strict transform of H at that stage. Neither predicate includes smoothness of the divisor, nor does the file prove their equivalence.

For a scheme smooth of fixed relative dimension over a characteristic-zero field and m ≥ 1, `mem_support_MC_iff` identifies the support of `MC f I m` with the order-≥m locus of I. The derivative-order identities give order at least two for `MC f I m` exactly at the order-≥(m+1) locus. Consequently its order is one where I has order m (`ord_MC_eq_one`) and zero below the mark (`ord_MC_eq_zero`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
