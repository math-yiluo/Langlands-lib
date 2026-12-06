# The nerve transition: the geometric transition realises the combinatorial one

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Kernel`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a family realizing an SNC divisor family on a smooth scheme over a perfect field, `nerve_blowUpPieces` gives the combinatorial update of the nerve after blowing up `centerOf S`, where S is a valid center. An old face survives exactly when it had nonempty intersection and contains no face of S. A new exceptional piece over a center face P meets a set T of strict transforms of old pieces exactly when the original intersection for T ∪ P is nonempty and P is not contained in T. Distinct exceptional pieces of this step do not meet, since their center strata are disjoint.

The proof projects intersections back to the original strata for necessity. For sufficiency over the center it takes a chart-origin point with exceptional generator a coordinate of P outside T; away from the center the blow-up is an isomorphism. `valid_blowUpPieces` and `toState_blowUpPieces` then transfer combinatorial validity and identify the new state with the actual combinatorial blow-up. `realizes_blowUpPieces` identifies the transported pieces with the supports of the transformed boundary: old labels collect strict transforms and the new label collects the preimages of the disjoint center strata.

`blowUpPieces_piece_eq_bot_iff` records piece death: the strict transform of an old piece is empty exactly when the piece was empty or its singleton is a face of S (the trivial blow-up of [Kol07, Warning 20]). `strictTransformCloseds_eq_support` identifies the closed-set strict transform, the closure of π⁻¹(C ∖ Z), with the support of the strict transform of the vanishing ideal of C.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Kernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
