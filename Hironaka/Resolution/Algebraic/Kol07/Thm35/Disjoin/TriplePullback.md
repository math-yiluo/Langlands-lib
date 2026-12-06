# The disjoined triple commutes with smooth pullback and base change

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.TriplePullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`collapse_comap`: along any morphism φ, collapsing a set of members of a divisor family commutes with the inverse image, since the collapsed member is a finite product of ideal sheaves and inverse images are multiplicative. `collapse_originalIdx_pullback` extends this, by recursion on the blow-up sequence and for a flat g, to the total transform with the marked original members collapsed. `collapsedFamily_pullback` is its last stage: for flat g, the collapsed family ∑ E^i of `S.pullback g` with the family `E.comap g` is the inverse image of that of S along `S.pullbackLastHom g`. The congruence lemmas (`collapse_congr_inst`, `collapsedFamily_congr` and others) let the collapse ignore its decidability instance and move along equalities of stages and of sequences.

`Triple.IsBaseChangeOf.isPullback_pullbackLastHom`: if T' is the base change of T along σ : k →+* L through p, then for every blow-up sequence S on T.X the last-stage lift `S.pullbackLastHom p` and `Spec σ` form a cartesian square with the composites to Spec L and Spec k; it is the stage square `isPullback_pullbackStageHom` at the last index.

`Triple.disjoinedMap g e` is `eqToHom ≫ pullbackLastHom g`, the lift of g : T'.X → T.X to the disjoined triples, given an equality e of `disjoinSeq T'.E` with the pullback of `disjoinSeq T.E`; `IsPullbackOf.disjoinSeq_eq` (g flat) and `IsBaseChangeOf.disjoinSeq_eq` supply e.

## Main results

- `disjoinedTriple_isPullbackOf`: for k of characteristic zero and g flat, if T' is the pullback of T along g, then `disjoinedTriple T'` is the pullback of `disjoinedTriple T` along `disjoinedMap`.
- `disjoinedTriple_isBaseChangeOf`: for σ : k →+* L between fields of characteristic zero, if T' is the base change of T along σ through p, then `disjoinedTriple T'` is the base change of `disjoinedTriple T` along σ through `disjoinedMap`.

The structure map and the ideal follow from `pullbackLastHom_comp_composite`, the family from `collapsedFamily_congr` and `collapsedFamily_pullback`, and the cartesian square from pasting the isomorphism square of the `eqToHom` onto `isPullback_pullbackLastHom`.

These are the disjoined-triple forms of [Kol07, 34.1] and [Kol07, 34.2], used for clauses (4) and (5) of [Kol07, Theorem 35].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/TriplePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
