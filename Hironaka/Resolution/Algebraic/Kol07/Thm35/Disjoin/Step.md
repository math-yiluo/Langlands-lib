# One disjoining step kills the top multiplicity

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Step`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth over a perfect field, let G be a finite indexed collection of members of an SNC family F, and suppose no m + 2 of them meet. `meetLocus_strictTransform_disjoinCenter` proves that after blowing up the multiplicity-(m + 1) center, no m + 1 of the strict transforms meet.

A hypothetical common point lies over exactly those m + 1 members. The center parameters pull back to multiples of an exceptional nonzerodivisor e. The strict-transform stalk formulas put every quotient by e in the maximal ideal at the common point. Since the pulled-back parameters generate (e), this gives e in the maximal ideal times (e); cancellation of e then puts 1 in the maximal ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/Step.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
