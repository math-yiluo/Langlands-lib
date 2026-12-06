# The full family, the functor `BD_{n,m,j}` and clause (1)

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Output`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field let the input triple have dimension at most n, D-balanced ideal I of maximum order m, and a selected boundary member Eʲ. The assignment B is defined on all marked triples of dimension at most n − 1 at mark m. `Hironaka.BD.isOrderSeq_rawSeq` verifies exact order m against the full boundary: the sequence is already admissible for the family with Eʲ removed, and its centres lie in the successive strict transforms of Eʲ, permitting that member to be restored in the simple-normal-crossings check. The general step is `IsOrderSeq.hasSncWith_totalTransformSeq_of_isEraseOf`: along an order-m sequence for E with one member deleted whose centres lie in the strict transforms of that member, every centre has simple normal crossings with the total transform of the full E; it is proved by induction along the sequence.

If B leaves maximum order strictly below the mark on its domain, `disjoint_cosupp_rawSeq` gives disjointness of the final order-m cosupport and the strict transform of Eʲ. A point of the latter lifts to the last stage of the hypersurface sequence; the zeroth derivative term of [Kol07, Corollary 89] would force order at least m for the final restricted ideal, contradicting the bound on B. `disjoint_cosupp_eraseEmpty_rawSeq` transports this through deletion: only the first centre can be empty, in which case its blow-up is trivial and `disjoint_eraseEmpty_cons_of_eq_top` carries the tail back along that isomorphism. `Hironaka.BD.functor` assigns the resulting order sequence without empty centres on `Domain n m j` (`functor_seq`, `exists_functor`). Its definition does not assume the final order bound for B; that hypothesis is used for the disjointness clause of [Kol07, Lemma 102].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Output.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
