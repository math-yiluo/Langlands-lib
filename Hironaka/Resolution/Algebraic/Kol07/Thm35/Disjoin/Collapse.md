# Declaring pairwise disjoint components a single divisor

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Collapse`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`isSnc_collapse` takes an SNC family on a scheme smooth over a field and a selected subfamily with pairwise disjoint supports. Replacing those members by their product ideal, as one member, leaves the family SNC. `exists_stalkIdeal_prod_eq_of_disjoint` shows that at a point on the product support its stalk equals the unique selected stalk present. The corresponding quotient by a regular parameter is regular, while the remaining local parameters and their distinct boundary assignments are unchanged.

`support_asSingle` identifies the support of the single product member with the union of the original supports. If `E.singularLocus` is empty, distinct members do not meet and `asSingle_isSnc` gives an SNC one-member family. This does not assert irreducibility of that member.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/Collapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
