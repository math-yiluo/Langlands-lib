# Clause (2) of Theorem 35: the pull-back of the ideal is monomial

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Monomial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a characteristic-zero marked triple in `BMOClassFree 1`, `BMO_one_comap_composite_eq_prod` expresses the pullback of the input ideal to the final stage as the product of the exceptional ideals from the steps, each pulled back along the subsequent maps. Exact division by the exceptional ideal at each step follows from the center order condition at mark 1. The final marked transform has maximum order below 1 and hence is the unit ideal, leaving only the exceptional factors.

`BP_isIdealOfSncDivisor` applies this formula after disjoining: the tail’s input ideal is the pullback of the original ideal, and the product of its pulled-back exceptional ideals defines an effective divisor supported on a simple normal-crossings family. The property is transported through the identifications for concatenation and empty-center deletion. This is a statement about the total pullback of I, not its strict transform.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization/Monomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
