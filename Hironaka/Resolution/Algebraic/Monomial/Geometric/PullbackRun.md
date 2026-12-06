# The pull-back of the realised Step 3 along a smooth surjection

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.PullbackRun`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

This file proves the first clause of [Kol07, 34.1] for the realised Step 3: along a smooth surjection h : Y → X, the realised Step 3 of a refining piece family Φ' on Y is the pull-back of the realised Step 3 of Φ on X.

`centerOf_eq_comap`: let Φ and Φ' realize SNC boundaries E and E', let Φ' refine Φ along h in the weak sense `RefinesAlongW` through ρ, with the member of each child equal to the pull-back of the member of its parent. Let S and S' be centres of the two states such that every face Q ∈ S' has ρ(Q) ∈ S and every point of Y over a face of S lies on a face of S'. Then `Φ'.centerOf S' = (Φ.centerOf S).comap h` ([Kol07, 30.1] for these centres). The proof compares stalks: through a point there is at most one face of a centre, so the face of S' through y maps onto the face of S through h(y), and the reduced stalk of a child is the pulled-back reduced stalk of its parent (`stalkIdeal_vanishingIdeal_piece_comap`).

For h flat, `blowUpPieces_refinesAlongW` (and `blowUpPieces_refinesAlong`, with the labels) shows that the blown-up families refine again along the induced morphism of blow-ups, with parent map `extendComp`; `totalTransform_component_memberOf_blowUpPieces` carries the member condition along.

`realizeAux_pullback_of_surjective`: for X and Y smooth and quasi-compact over perfect fields k and k', each smooth of some relative dimension ≤ n, h flat and surjective, valid families with the hypotheses above, and `Refines ρ` between their states, the realisation on Y of the chain run (`chainRun`) of a run L equals `(realizeAux Φ m L).pullback h`. The proof is an induction on L; the induced morphism of blow-ups is again flat and surjective.

`realize_pullback_of_surjective`: for X smooth and quasi-compact over a perfect field, h smooth and surjective with h ≫ f quasi-compact, both of relative dimension ≤ n, Φ realizing an SNC E, and Φ' valid, refining Φ along h (`RefinesAlong`) and realizing E.comap h, one has `Φ'.realize n m hV' = (Φ.realize n m hV).pullback h`, with no empty blow-ups to delete.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/PullbackRun.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
