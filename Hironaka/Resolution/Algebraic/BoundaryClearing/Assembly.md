# Assembly of `BD_{n,m,j}`: the tuning layer, the mark `0`, and the data of clause (3)

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Assembly`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `Hironaka.BD.totalFunctor` splits the boundary-clearing order-sequence assignment by the mark. At zero, where maximum order at most 0 makes I the unit ideal, `zeroFunctor` takes the one-step blow-up of the whole boundary member Eʲ and deletes the blow-up if its centre is empty; no inductive input is used. For m ≥ 1, `dataFunctor` assumes a marked sequence assignment defined on all triples of dimension at most n − 1 at the tuning mark s(m). `tunedFunctor` uses the supplied assignment on a tuned triple when maximum order equals m and the empty sequence when it is less. `domain_tuned` verifies the dimension bound, D-balancedness and exact tuned maximum order with the boundary unchanged. These constructions supply the sequence; the disjointness and functoriality clauses are separate.

For [Kol07, Lemma 102, clause (3)], `hypersurfaceTriple` forms the marked triple on Eʲ from an ideal J nonzero on each irreducible component, with mark one and boundary obtained by deleting Eʲ, restricting the other members, and appending an empty member. Smoothness and simple normal crossings give dimension at most n − 1 (`hasDimLE_hypersurfaceTriple`). If I is the pushforward of J along the closed immersion of Eʲ, `maxOrd_le_one_of_eq_map` bounds the ambient maximum order by one: I contains the smooth divisor ideal and has unit stalks off the divisor. The dimension bound and the existence of position j then give `bdClass_one_of_eq_map` without a characteristic-zero hypothesis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
