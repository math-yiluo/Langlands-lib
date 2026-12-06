# The smooth window at a regular point of `Y`, and clause (b) for `BED`

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedRegWindow`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `isPrime_stalkIdeal_of_mem_smoothLocus` uses the regular local quotient at a smooth point of the closed subscheme to obtain a prime ideal of the ambient stalk. Thus `eq_of_specializes_of_mem_smoothLocus` shows that only one component can specialize to that point, by comparison of minimal primes.

For an empty-boundary triple with reduced closed subscheme, `exists_smoothWindow_of_mem_smoothLocus` chooses an affine neighborhood excluding the other components and the nonsmooth locus of the closed subscheme. There the defining ideal equals the restriction of the one component ideal: the supports agree and both are reduced. This gives the input for the smooth-window avoidance theorem. `BED_center_disjoint_reg` excludes the image of a center point on the strict transform from the original smooth locus. The proof actually uses only the center condition; the statement retains the strict-transform hypothesis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedRegWindow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
