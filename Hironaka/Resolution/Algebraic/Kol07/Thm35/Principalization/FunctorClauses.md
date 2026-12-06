# Kollár's Theorem 35: functorial principalization

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.FunctorClauses`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`AlgebraicGeometry.exists_functorial_principalization` takes a smooth equidimensional algebraic scheme in characteristic zero, an ideal sheaf I with nonzero stalks, and an ordered simple normal crossings boundary E. It gives a blow-up sequence with smooth centers having simple normal crossings with the transformed boundary. The total pullback of I is the ideal of a simple normal crossings divisor. The composite is an isomorphism off the union of the cosupport of I and the singular locus of E.

Smooth surjections give exact pullback of the sequence; general smooth morphisms give pullback with empty blow-ups deleted. The theorem also gives field-change compatibility and a pushforward statement for closed embeddings with empty boundary on both sides and with the ambient ideal the pushforward of the smaller ideal. Comparisons of triples use their compatible ordered boundaries; there is no assertion of invariance under arbitrary reordering.

The proof takes the sequence `Hironaka.Sequence.BP` and assembles its geometric and comparison clauses. For closed embeddings, it first identifies the two empty boundary presentations on the smaller scheme and then uses the pushforward theorem.

## References

[Kol07, Theorem 35 and 34.1–34.3].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization/FunctorClauses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
