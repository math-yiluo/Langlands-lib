# Derivatives commute with completion

Module `Hironaka.Algebra.Local.DerivativeCompletion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a regular local ℚ-algebra with coordinates c, and assume that its completion R̂ is regular local, so that it carries the completed coordinates ĉ = `c.adicCompletion`, with ∂̂ᵢ(ι f) = ι(∂ᵢ f) (`IsLocalRing.RegularCoords.adicCompletion_pderiv_algebraMap`). Applying the map formula `D_map` to ι : R → R̂ and iterating gives D(IR̂) = D(I)R̂ and Dʳ(IR̂) = Dʳ(I)R̂ (`IsLocalRing.RegularCoords.D_adicCompletion`, `IsLocalRing.RegularCoords.Dpow_adicCompletion`), hence MC(IR̂) = MC(I)R̂ (`IsLocalRing.RegularCoords.MC_adicCompletion`) [Kol07, Lemma 74(5)]. `IsLocalRing.RegularCoords.D_range_adicCompletion_map_subtype` restates the first with IR̂ read as the image of the completion of the module I.

For a Noetherian local ring, IR̂ ∩ R = I, so extension reflects inclusions (`IsLocalRing.map_adicCompletion_le_iff`), and D(IR̂) ∩ R = D(I), MC(IR̂) ∩ R = MC(I). Since extension preserves products, `IsLocalRing.RegularCoords.isMCInvariant_adicCompletion_iff` shows that I is MC-invariant for m, MC(I)·D(I) ⊆ I, if and only if IR̂ is.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/DerivativeCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
