# The loop on a smooth `Y`: the invariant through the rounds

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedNilInvariant`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Invariant I E C` requires an empty boundary, a product decomposition of `I` into reduced component ideals from `C` with pairwise disjoint supports, and regular quotient stalks on its support. `Core k` is the first-center statement for a nonunit mark-one ideal with an empty boundary and regular quotient stalks: the run starts with a center containing a generic point of its support.

At stage zero, `isolatedAt_cons_zero_I_eq_prod` uses the comaximal colon formula to delete the absorbed factors. `invariant_prod_filter` preserves the invariant under filtering: on a surviving support the other factors have unit stalks, so the regular quotient is unchanged there. `invariant_isolated_of_cons` applies it to isolation. Given `Core k`, `length_bedAux_eq_zero_of_invariant` uses strong induction on `C.card`: a nonempty set forces an absorption at index zero by the core statement, so the kept prefix contributes no blowups; the remaining product has fewer factors. The empty set gives the unit ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedNilInvariant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
