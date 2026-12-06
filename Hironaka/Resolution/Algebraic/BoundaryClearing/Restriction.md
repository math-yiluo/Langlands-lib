# The restriction to `S = E^j`: the restricted marked triple and the output sequence

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Restriction`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple over a characteristic-zero field and S = Eʲ, `Hironaka.BD.isSnc_restrictedFamily` shows that the restriction to S of the boundary with Eʲ deleted is snc. Restriction of the simple-normal-crossings coordinates gives the local equations, and the restricted members are regular. `centerS` is the pullback of the initial centre Z₋₁ to S, with zero stalks on its support (`stalkIdeal_centerS_eq_bot`). Thus it has simple normal crossings with the restricted boundary, being given there by the empty subset of coordinates (`hasSncWith_centerS`). The induced map of blow-ups has kernel the strict transform of S (`ker_blowUpMap_component`).

If the maximum order equals m, `markedTransform_centerS_eq` compares the controlled transform of the restriction with the restriction of the ambient weak transform: the ambient exceptional ideal to the mth power divides the total pullback, and exact order identifies the weak and marked transforms. This handles the case where the centre is locally all of S, rather than applying [Kol07, Lemma 62] directly. With D-balancedness, `restrictedTriple` packages the blown-up S, that marked ideal, mark m and the total transform of the restricted boundary. The ideal is nonzero everywhere by the strict-transform comparison, and the dimension bound drops to n − 1. `restrictedTripleD` and `rawSeqD` use the analogous data for a specified divisor and remaining family, under `RestrictedHyps`.

`rawSeq` pushes the initial restricted blow-up followed by B on that triple forward to X; `tailSeq` pushes only the latter sequence into the first ambient blow-up. B must cover all marked triples of dimension at most n − 1 at mark m. `Domain` imposes D-balancedness and exact maximum order, not just an upper bound. See [Kol07, Lemma 102].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
