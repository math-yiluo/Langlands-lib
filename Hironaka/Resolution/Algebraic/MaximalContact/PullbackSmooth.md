# Hypersurfaces of maximal contact under smooth pull-back

Module `Hironaka.Resolution.Algebraic.MaximalContact.PullbackSmooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme X smooth of specified relative dimension over a field and a smooth morphism h into X, `isMaximalContact_comap_of_smooth` shows that static maximal contact survives inverse image. The maximal contact ideal MC(I) = D^{m−1}(I) commutes with smooth pullback ([Kol07, Lemma 74 (4)]), so the inclusion of the ideal of H in MC(I) pulls back to the inclusion of the ideal of h⁻¹(H) in MC(h*I), with the same mark m.

In characteristic zero, `Hironaka.Snc.isSmoothDivisor_comap_of_smooth` shows that the pullback of a smooth divisor on a smooth k-scheme remains a smooth divisor. It puts the divisor in a singleton simple-normal-crossings family, uses smooth pullback of that family, and reads off the smooth-divisor property for its member on the regular source.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/PullbackSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
