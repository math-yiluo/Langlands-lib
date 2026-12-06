# The order along a closed subset and the maximal order

Module `Hironaka.Scheme.IdealSheaf.Order.Along`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed subset Z, `Closeds.genericPoints` consists of points of Z that have no distinct generalization in Z. On a quasi-sober T₀ space, `Closeds.mem_genericPoints_iff` characterizes these by maximal irreducible closures in Z; for irreducible closed Z, `IrreducibleCloseds.genericPoints_eq` gives the singleton of its generic point. The proof passes between generalization and closure inclusion and uses uniqueness of generic points.

On a scheme, `ordAlong` of I on irreducible closed Z is the stalk order at that generic point. The predicates `OrdAlongEq` and `LeOrdAlong` test equality and lower bound at every generic point of an arbitrary closed subset, respectively. These conditions are vacuous on the empty subset; on an irreducible closed subset they reduce to `ordAlong` (`ordAlongEq_iff`, `leOrdAlong_iff`). In contrast, `maxOrdAlong` is the supremum in ℕ∞ over all points of a set, not just the generic ones; this file does not show that it is attained or finite. These are Kollár's conventions of [Kol07, Definition 47]. The lemma `exists_affineOpens_of_not_mem_sup` gives an affine neighborhood disjoint from a finite union of closed sets when the point lies outside that union.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Along.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
