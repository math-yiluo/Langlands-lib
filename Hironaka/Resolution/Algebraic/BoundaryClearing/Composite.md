# The composite sequence on `S = E^j` and going up

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Composite`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Write S = Eʲ and let the restricted centre be the pullback of Z₋₁ to S. `Hironaka.BD.map_centerS` pushes its ideal back to Z₋₁ using the containment of the immersion kernel. Over a characteristic-zero field, `smooth_centerS` transfers smoothness by the isomorphism of the centre subschemes, and `leOrdAlong_centerS` gives order at least m for the restricted ideal, since order cannot decrease on restriction. `exceptionalDivisor_centerS_eq_top` needs no characteristic-zero hypothesis: the restricted blow-up maps into the strict transform of Eʲ, whose points lie over the complement of Z₋₁. The restricted triple keeps mark m; its ideal is the pullback along τ = `blowUpMap ι Z₋₁` of the ambient weak transform I₀ (`restrictedTriple_I_eq_comap`), and its old boundary members are the pullbacks along τ of the transforms of the members of E other than Eʲ (`restrictedTriple_E_component_inl`).

Let I be D-balanced of maximum order m, and B an order-at-least assignment defined on the restricted triple. `isOrderGeSeq_cons_centerS` shows that the composite sequence on S, the restricted centre followed by B's output, is of order at least m from (S, I|_S, m, (E − Eʲ)|_S), by checking the first centre and then B's own condition. Its pushforward starts with the blow-up of Z₋₁ (`take_one_rawSeq`); For T of dimension at most n and B defined on all marked triples of dimension at most n − 1 at mark m, `isOrderSeq_rawSeq_erase` uses going up for the D-balanced I to give a sequence of order m from (X, I, E − Eʲ); after its first step, `isOrderSeq_pushforward_restricted` gives that the pushed-forward tail is of order m from (X₀, I₀, E₀ − Eʲ). Each centre lies in the then-current strict transform of Eʲ, and only the first can be empty (`center_rawSeq_ne_top_of_pos`), since pushforward along a closed immersion reflects a unit ideal. See [Kol07, Theorem 84] and [Kol07, Lemma 102].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Composite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
