# The blow-up of a scheme along an ideal sheaf

Module `Hironaka.Scheme.BlowUp.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an ideal sheaf `I` on a scheme `X`, `Scheme.IdealSheafData.blowUp I` is the blow-up `Proj_X (⨁ Iⁿ)`, glued from the affine blow-ups `Proj Rees(I(U))` over the affine opens `U` of `X`, and `blowUpπ I : blowUp I ⟶ X` is the blow-up map. The gluing hypothesis, `affineBlowUpNatTrans_equifibered`, says the naturality squares of the affine blow-ups are pullbacks; it is the open-restriction square of the affine blow-up (`affineBlowUp.isPullback_mapHom`) pasted with the isomorphisms `Spec Γ(X, U) ≅ U`. `exceptionalDivisor D` is the inverse image ideal sheaf `D.comap D.blowUpπ` of the centre on the blow-up, whose closed subscheme is `π⁻¹(V(D))`.

The centre may be any closed subscheme, not necessarily non-singular or nonempty. The file proves nothing about `exceptionalDivisor` (for instance that it is invertible); it is only a definition here.

References: [Sta, Tag 01OF], [Sta, Tag 01LH], [Hau14, Definitions 4.4 and 4.7], [Kol07, Notation 19], [Hir64, Ch. 0, §2 and §5].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
