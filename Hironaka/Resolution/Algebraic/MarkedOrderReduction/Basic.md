# The marked order-reduction functor `BMO_{n,m}`: its class and its data

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MarkedTriple.BMOClass n m` requires a positive mark m, a smooth relative dimension bounded by n, and equality of the triple's mark with m. The bound is not a requirement that the dimension be exactly n.

`BMOData n m` specifies, over every characteristic-zero field, an order-≥m blow-up assignment on this class. Its final marked transform has maximum order strictly below m. The assignments commute with smooth morphisms and field change and are indifferent to empty boundary members. Agreement with ordinary order reduction at maximal order is not a field of this structure. `BMOData.ext` proves equality from equality of the assigned sequences on every input, using extensionality of the assignment and proof irrelevance for the properties.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
