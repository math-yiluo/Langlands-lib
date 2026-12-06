# The monomial split, II: orders at the generic points of the components

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.SplitOrder`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a Noetherian space smooth over a field with a simple-normal-crossings divisor family E, take a generic point η of the support of member i. `Snc.stalkIdeal_monomial_genericPoint` identifies the stalk of `E.monomial a` there with the `a η`-th power of the stalk ideal of member i. The component through η contributes this power, and every other member contributes the unit ideal. In characteristic zero, `Snc.ord_monomial_genericPoint` evaluates the order of this power as exactly `a η`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/SplitOrder.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
