# Piece families: the geometric state of the monomial procedure

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Pieces`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`PieceFamily` lists closed pieces, their divisor labels and their natural exponents. `faceSet` intersects the pieces of a finite set of indices, while `nerve` keeps nonempty sets of live indices with nonempty intersection. `IsValid n m` is the validity predicate of the combinatorial state on the family's data, and `toState` builds that state, each data field being the family's by definition. `faceIdeal` sums the vanishing ideals of the pieces of a face, and `centerOf` takes the product of the face ideals. `faceAt` lists all live pieces through a point; `exponentAt` is the maximum of their exponents, not their sum.

`blowUpPieces` strictly transforms old pieces, keeping their labels and exponents. It appends one exceptional piece for each face P of the center, the preimage under the blow-up of the face set of P, all with the new divisor label, and with exponent `total P − m` (truncated subtraction). Since labels and exponents follow the combinatorial transition, `toState_blowUpPieces_of_nerve_eq` gives `toState (Φ.blowUpPieces S m) = (toState Φ).blowUp S` once the two nerves agree; that agreement is proved elsewhere. A new piece may be reducible, so pieces are irreducible components only at the input. `Realizes E e` says that each member of E is the union of the pieces carrying its label, and that pieces with the same label are pairwise disjoint. `RefinesAlong` describes a pullback by disjoint children of each piece, with its label and exponent preserved. `restrictNerve` keeps precisely the faces of the nerve whose intersections have nonempty preimage; it is again valid (`valid_restrictNerve`), and `restrictState` is the corresponding state.

`ofDivisorFamily` constructs the input from an enumeration of the generic points of the boundary members, using their closures and the given exponent function on those points. `realizeAux` recursively blows up each center in a supplied list on the current piece family; `realize` uses the list from the monomial algorithm. `stagePieces` and `stageIso` (built from `extendIso`, which sends the exceptional divisor to the last label) record the geometric pieces and the extended label correspondence throughout this recursion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Pieces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
