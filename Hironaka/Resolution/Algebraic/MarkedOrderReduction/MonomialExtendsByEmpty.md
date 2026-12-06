# The monomial ideal of a family ignores unit members

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.MonomialExtendsByEmpty`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

If a divisor family E extends E′ by unit-ideal members, `prod_component_of_extendsByEmpty` identifies the product of G over E with the product over E′, for any function G from ideals to a commutative monoid with G(⊤) = 1. The proof reindexes along the given injection and discards factors outside its image, all of which are 1. Applying this with the product of powers of reduced component ideals as G gives `monomial_of_extendsByEmpty` for every exponent function. A unit ideal has empty support and hence contributes an empty product.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/MonomialExtendsByEmpty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
