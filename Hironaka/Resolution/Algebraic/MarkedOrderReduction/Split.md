# The monomial split, I: monomials of a normal-crossings family at a point

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Split`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

If each divisor-family member has finitely many support generic points, `stalkIdeal_monomial` computes the stalk of its monomial ideal by taking the same products of powers of the component stalk ideals. This follows from preservation of finite products and powers by taking stalk ideals.

On a Noetherian space smooth over a field, with a simple-normal-crossings family, `Snc.stalkIdeal_monomial_eq_span` identifies the monomial stalk as principal with a nonzero generator. Each member through the point contributes the corresponding local parameter to the prescribed power for its unique component there. The other members contribute the unit ideal. The regular local stalk is a domain, so the product of these parameter powers is a nonzerodivisor. The stalk criterion then gives `Snc.isInvertible_monomial`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Split.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
