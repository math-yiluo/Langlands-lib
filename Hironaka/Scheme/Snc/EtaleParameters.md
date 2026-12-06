# Coordinates at a point of an étale chart

Module `Hironaka.Scheme.Snc.EtaleParameters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A derivation sends the square of the maximal ideal into the maximal ideal by Leibniz. Thus for elements in the maximal ideal, derivations taking the Kronecker values on them show linear independence of their cotangent classes by reduction modulo the maximal ideal. In a regular local ring `exists_span_eq_maximalIdeal_of_linearIndependent` extends such a list to a regular system of parameters by completing a basis of the cotangent space and lifting the new basis elements.

If evaluation at n elements of a k-algebra A is étale from the polynomial algebra, `exists_span_eq_maximalIdeal_of_etale_coordinates` gives regularity of the local ring at a prime q and extends the images of those coordinates lying in q to a regular system of parameters. Regularity holds because A is smooth over k. The partial derivatives of the polynomial algebra extend to k-derivations of A, since A is formally smooth over the polynomial algebra, then to the localization, and detect the required independence. Only the coordinates lying in q are among the given parameters; the others are units in the local ring.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/EtaleParameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
