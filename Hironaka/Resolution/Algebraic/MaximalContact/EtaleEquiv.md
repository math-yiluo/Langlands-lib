# Étale equivalence of hypersurfaces of maximal contact

Module `Hironaka.Resolution.Algebraic.MaximalContact.EtaleEquiv`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`AgreeOn ψ ψ′ M` means equality of the two composites from the closed subscheme cut out by M, not merely agreement on its points. `EtaleEquiv f I m E H H′` specifies two étale maps from a common scheme U to X over the field. Each image contains the order-≥m locus of I, without a surjectivity requirement on all of X. The inverse images of H and H′ agree, the inverse images of I agree, and the two maps pull back each member of E to the same ideal. The maps agree on the closed subscheme defined by the maximal-contact ideal of the pulled-back I.

For X smooth over the field and ψ étale, `MC_comap_of_etale` gives MC(ψ*I) = ψ*MC(I), the maximal-contact ideal of ψ*I taken for the structure map ψ ≫ f; it is the smooth pullback of iterated derivative ideals. `EtaleEquiv.refl` uses the two identity maps.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/EtaleEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
