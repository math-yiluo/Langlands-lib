# The geometric Step 3 as a blow-up sequence of order `≥ m`

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.OrderSeq`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Throughout, k is a field of characteristic zero, f : X → Spec k is smooth and quasi-compact and smooth of some relative dimension n' ≤ n, E is a simple-normal-crossings boundary on X, and the piece family Φ is valid for (n, m) and realizes E through an order isomorphism e. The results concern `PieceFamily.realize`, the blow-up sequence obtained by blowing up the centres of the combinatorial Step 3 run, and the marked monomial ideal (E.monomial Φ.exponentAt, m).

`markedTransformSeq_realize`: at every stage i the marked transform of (E.monomial Φ.exponentAt, m) equals the monomial ideal of the stage-i piece family on the stage-i total transform of E, the recursion (1′) of [Kol07, Definition 66] computed. `markedTransformSeq_realizeAux` proves the same along any run of the combinatorial state, by induction on the list of centres, applying the one-blow-up formula `markedTransform_monomial` at each step; each centre is a choice of the stage state, all of whose faces have exponent sum ≥ m.

`realize_isOrderGeSeq` (from `isOrderGeSeq_realizeAux`, the same along any run): the sequence satisfies conditions (2′)–(4′) of [Kol07, Definition 66] for the marked monomial ideal and E: every centre is smooth over k, has simple normal crossings with the stage boundary, and the stage marked transform has order ≥ m along it.

`realize_maxOrd_lt`: the maximal order of the final marked transform is < m. The order at a point equals the exponent sum of the face of pieces through it (`ord_monomial_eq_total`); on the final boundary that face lies in the nerve of the end state of Step 3, whose faces all have sum < m (`step3_maxOrd_lt`), and off the boundary the face is empty, of sum 0.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/OrderSeq.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
