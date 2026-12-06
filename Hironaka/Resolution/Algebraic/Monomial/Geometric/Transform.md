# The marked transform of the monomial ideal

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Transform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a piece family Φ realizing an SNC boundary E on a Noetherian scheme with regular local rings, `stalkIdeal_monomial_exponentAt` computes the stalk at x of the marked monomial ideal `E.monomial Φ.exponentAt` as the product, over the pieces c through x, of the stalk of the reduced ideal of c raised to its exponent a_c; at most one piece of each member passes through x. `monomial_exponentAt_eq_prod` gives the global form ∏_{c < nextComp} 𝓘(D_c)^{a_c}. No structure morphism is assumed, so these apply on the blow-up as well.

Now let f : X → Spec k be smooth over a perfect field, Φ valid for (n, m) and realizing E, and S a centre of its state. The two `stalkIdeal_vanishingIdeal_blowUpPieces_piece_*` lemmas give the stalks of the ideals of the transported pieces: the strict transform of the old piece's ideal, and the exceptional ideal for a new piece at a point over its face set. `stalkIdeal_comap_pieceIdeal_eq`: at a point of the blow-up over the face set of Q ∈ S, the pull-back of the ideal of a piece c is its strict transform times the exceptional ideal if c ∈ Q, and the strict transform alone if c ∉ Q ([Hau14, Proposition 5.4]).

With f also quasi-compact and every face P ∈ S of exponent sum ≥ m, `comap_monomial_eq` multiplies these stalk identities: the pull-back of the marked monomial ideal is the m-th power of the exceptional ideal times the monomial ideal, on the total transform of E, of `Φ.blowUpPieces S m`, whose new piece over P has exponent sum(P) − m. Off the exceptional divisor the blow-up is an isomorphism and no new piece passes. `markedTransform_monomial` divides out that power: the marked transform ([Kol07, Definition 60]) of the marked monomial ideal is the monomial ideal of the transported family.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Transform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
