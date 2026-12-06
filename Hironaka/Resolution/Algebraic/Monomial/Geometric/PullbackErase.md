# Functoriality of the realised Step 3 under flat morphisms: the general fold

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.PullbackErase`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

This file proves the second clause of [Kol07, 34.1] for the realised Step 3: for a family Φ' on Y refining Φ on X along a flat h : Y → X (not necessarily surjective), the realisation on Y is the pull-back of the realisation on X with the empty blow-ups deleted.

`realizeAux_pullback_eraseEmpty`: let X → Spec k and Y → Spec k' be smooth and quasi-compact over perfect fields, each smooth of some relative dimension ≤ n, let h be flat, let Φ realize an SNC boundary E and Φ' an SNC boundary E', both valid for (n, m), let Φ' refine Φ along h in the weak sense `RefinesAlongW` through ρ, with the member of each child equal to the pull-back of the member of its parent, and let L be a run of Φ's state with `IsChainE ρ` relating the two states along L. Then `realizeAux Φ'` of the chain run with skips (`chainRunE`) equals `((realizeAux Φ m L).pullback h).eraseEmpty`. The proof is an induction on L. When some face of Y lies over the centre, the centre on Y is the pull-back of the centre on X, the blown-up families refine again, and the cell is kept. When none does, the pulled-back centre is the unit ideal (`comap_centerOf_eq_top`; conversely `comap_centerOf_ne_top`), the cell is deleted, and the refinement persists along the inverse of the trivial blow-up of Y followed by the induced map of blow-ups (`refinesAlongW_skip`, `totalTransform_component_memberOf_blowUpPieces_skip`).

`realize_pullback_eraseEmpty`: for X smooth and quasi-compact over a perfect field k, h smooth with h ≫ f quasi-compact, both of relative dimension ≤ n, Φ realizing an SNC E, Φ' valid, refining Φ along h (`RefinesAlong`) and realizing E.comap h, one has `Φ'.realize n m hV' = ((Φ.realize n m hV).pullback h).eraseEmpty`. The run on Y is the chain run with skips of the run on X, by `step3_chainE` applied to the refinement and the restricted state.

Among the helpers, `strictTransform_of_eq_top` says that the strict transform along a centre equal to ⊤ is the pull-back.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/PullbackErase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
