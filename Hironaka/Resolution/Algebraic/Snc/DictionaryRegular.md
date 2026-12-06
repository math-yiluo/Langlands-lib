# The dictionary, continued: components of a regular closed subscheme

Module `Hironaka.Resolution.Algebraic.Snc.DictionaryRegular`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a regular closed subscheme and a generic point of its support specializing to x, `stalkIdeal_vanishingIdeal_closure_eq_of_isRegular_subscheme` identifies the stalk of the reduced component ideal with the member ideal itself at x. The component stalk is a minimal prime over the latter, which is prime since the quotient stalk is regular local. Uniqueness of the component through x then gives `finprod_stalk_eq_of_specializes_of_isRegular_subscheme`: the product of component stalk powers reduces to the power for that one component; the other factors are units.

For an SNC family with regular ambient stalk at a member's component generic point, `notMem_support_of_ne_of_isSnc` excludes all other members there. The first member's parameter generates the maximal ideal, and another member would require a distinct regular parameter divisible by it.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Snc/DictionaryRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
