# The first center `Z_{-1}` is a trivial smooth blow-up of order `m`

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Center`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple and boundary member Eʲ, the ideal Z₋₁ cuts out the selected irreducible components with their reduced structure. Since Eʲ is reduced (`isReduced_component`, its stalks being regular), Eʲ ≤ Z₋₁ as ideal sheaves (`component_le_Zminus1`). `Hironaka.BD.stalkIdeal_Zminus1_eq` identifies its stalk with that of Eʲ at points on the centre: select a component through the point, use minimal primes of the boundary stalk, and use primality of that stalk from the simple-normal-crossings parameters. Thus `hasSncWith_Zminus1` uses the one boundary coordinate, and `isInvertible_Zminus1` uses that this parameter is a nonzerodivisor (off the centre the ideal is the unit ideal). Consequently `isIso_blowUpπ_Zminus1` proves that the blow-up map is an isomorphism.

`mem_genericPoints_support_Zminus1_iff` identifies the generic points with exactly those selected by the order bound. If the global maximum order of I equals m, this gives `ordAlongEq_Zminus1`. Over a characteristic-zero field the centre is smooth by the simple-normal-crossings criterion, (`smooth_Zminus1`), yielding `isOrderBlowUp_Zminus1` and then `isOrderSeq_piMinusOne` for the one-step sequence. Only smoothness, and so these last two, assumes characteristic zero; `ordAlongEq_Zminus1` and the last two assume max-ord I = m. The snc, invertibility and isomorphism results need neither. See [Kol07, Definition 65] and [Kol07, Lemma 102].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Center.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
