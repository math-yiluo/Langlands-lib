# Affine blow-ups and their gluing datum

Module `Hironaka.Scheme.BlowUp.AffineBlowUp.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`affineBlowUp I` is `Proj` of the Rees algebra of an ideal `I` in a commutative ring `R`; `affineBlowUp.π` uses the identification of the degree-zero ring with `R`. If `φ : R → S` extends `I` to exactly `J`, `mapOfEq` gives a morphism `Bl_J(Spec S) → Bl_I(Spec R)` lying over `Spec.map φ` (`mapOfEq_π`); `mapHom` is the same map for a morphism of `CommRingCat`. The graded Rees map satisfies the irrelevant-ideal condition for `Proj.map`; the identity, composition and projection lemmas come from the corresponding graded maps. This functorial map is not by itself a base-change isomorphism for arbitrary `φ`.

For a scheme with ideal sheaf `I`, `affineBlowUpFunctor` takes affine opens to the blowups of their section rings and uses restriction and the extension formula for the ideals on smaller opens. `affineBlowUpNatTrans` gives the projections to the opens. With the pullback squares of this natural transformation supplied as a hypothesis, `relativeGluingDataOf` and `blowUpOf` glue these schemes and `blowUpOf.π` maps the result to the original scheme.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/AffineBlowUp/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
