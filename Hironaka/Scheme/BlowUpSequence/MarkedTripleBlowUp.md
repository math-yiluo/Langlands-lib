# Generalities on a marked triple and one smooth blow-up

Module `Hironaka.Scheme.BlowUpSequence.MarkedTripleBlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`pow_exceptionalOrderAlong_dvd` proves divisibility by the power at the defined exceptional order: a bounded nonempty set of natural-number exponents attains its supremum, and if all powers divide, the order convention gives exponent zero. `isNonzeroEverywhere_mul` uses that the smooth ambient stalks are domains, so products of nonzero ideals remain nonzero. For a marked triple, `isOrderGeSeq_single` turns one smooth admissible blowup into an order-at-least sequence of length one using the empty tail. `support_exceptionalDivisor_le` includes the exceptional support in the support of the total boundary because it is the newly appended member.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/MarkedTripleBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
