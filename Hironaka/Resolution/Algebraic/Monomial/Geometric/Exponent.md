# The exponents of a piece family and the order of its monomial ideal

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Exponent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

If a piece family realizes an SNC boundary, at the generic point of a boundary component on a regular stalk exactly one live piece occurs (`faceAt_eq_singleton_of_mem_genericPoints_of_regular`). Indeed no other boundary member contains that generic point, and pieces with the same label are disjoint. Thus the exponent read there is the component exponent. For the family built from a divisor family on a smooth scheme, `monomial_exponentAt_ofDivisorFamily` recovers the monomial ideal of the input exponents.

For a quasi-compact smooth scheme over a characteristic-zero field, `ord_monomial_eq_total` computes the order of the associated monomial at any point as the sum of the exponents of its face, the pieces containing it. Adapted parameters give a product with one factor per member through the point; orders add on the regular local stalk. `leOrdAlong_centerOf` then gives order at least m along the center formed by a valid family of faces whose totals are all at least m, since each such face through a point is contained in its face of all pieces.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Exponent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
