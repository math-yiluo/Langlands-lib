# The order under the local maps of étale and smooth algebras

Module `Hironaka.Algebra.Local.OrderSmooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let q ⊂ S be a prime lying over p ⊂ R. For an étale R-algebra S, `ordFaithful_localRingHom_of_etale` shows that R_p → S_q reflects maximal-ideal powers. The localized map is flat and local; formal unramifiedness identifies the extension of the source maximal ideal with the target maximal ideal. Faithful flatness then reflects membership in its powers.

If S is finitely presented and smooth at q, `ordFaithful_localRingHom_of_isSmoothAt` gives the same conclusion. A principal open neighborhood of q is standard étale over a finite polynomial algebra over R. Localizing at the corresponding primes factors the local map into the polynomial and étale cases, up to the localization isomorphism. Composition preserves reflection.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/OrderSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
