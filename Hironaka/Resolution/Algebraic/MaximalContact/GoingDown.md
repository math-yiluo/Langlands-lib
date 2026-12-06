# Going down: restriction of an order-`m` sequence to a hypersurface of maximal contact

Module `Hironaka.Resolution.Algebraic.MaximalContact.GoingDown`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let f : X → Spec k. If H has dynamic maximal contact for (I, m), `strictTransformSeq_le_center_of_isDynamicMaximalContact` reads the defining condition on the open X itself: every centre Z_i of a smooth blow-up sequence of order m for (X, I) with empty boundary lies in the strict transform H_i. Hence the restriction S|_H (pullback along H → X) is a smooth blow-up sequence (`isSmooth_pullback_of_isDynamicMaximalContact`), and `pullback_injective_of_isDynamicMaximalContact` shows that two such sequences with the same restriction are equal, since pushing forward the restriction gives back the sequence when the centres lie in the H_i.

The rest of the file assumes char k = 0 and f smooth of relative dimension n. `leOrdAlong_comap`: ord_Z I ≥ m implies ord_{g⁻¹Z}(g*I) ≥ m for every morphism g, because the order at a point goes up under pullback. `weakTransformSeq_comap_pullbackStageHom` (Lemma 62 iterated): for a sequence of order m for (X, I, E), the marked transforms of I|_H along S|_H are the restrictions of the weak transforms I_i to the H_i.

`isOrderGeSeq_pullback_of_strictTransformSeq_le` (going down): for a smooth divisor H with `E.append H` simple normal crossing, a sequence of order m for (X, I, E) whose centres lie in the H_i restricts to a smooth sequence of order ≥ m for (H, I|_H, m, E|_H). Normal crossings of Z_i with E_i + H_i pass to Z_i and E_i|_{H_i} inside H_i, and the order condition follows from the two results above. Corollaries: `isOrderGeSeq_pullback_of_isMaximalContact` (static maximal contact, m ≥ 1, the centres lying in the H_i by Theorem 80 (1)) and `isOrderGeSeq_pullback_of_isDynamicMaximalContact` (dynamic maximal contact, empty boundary). `not_component_subset_center_pullback`: if moreover I|_H is nonzero on every component of H and m ≥ 1, no centre of S|_H contains an irreducible component of its stage.

## Watch for

The three results of the first paragraph need no characteristic or smoothness hypothesis on X. Going down takes the containment of the centres in the H_i as a hypothesis; the two corollaries supply it.

## References

[Kol07, 51.1, Definition 78, Lemma 62, Theorem 80 (1), Corollary 85].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/GoingDown.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
