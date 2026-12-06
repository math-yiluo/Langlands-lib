# Formal equivalence of hypersurfaces of maximal contact at a point

Module `Hironaka.Resolution.Algebraic.MaximalContact.FormalEquiv`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`completionIdeal J p` extends the stalk ideal of J to the maximal-adic completion at p. On locally Noetherian schemes `completionIdeal_le_iff` reflects inclusions by faithful flatness. `FormallyEquivalentAt f I m E H H′ p` asks for a k-algebra automorphism of the completed local ring mapping the completed ideal of H′ to that of H, fixing the completed I and each completed boundary ideal, and satisfying `h − φ h ∈ MĈ` for all elements h. The predicate itself does not impose maximal contact, smoothness or closedness of p.

Over a characteristic-zero field with X smooth of fixed relative dimension, choose regular stalk coordinates whose derivations are k-linear and span the k-derivations. `stalkIdeal_MC` computes the contact ideal from iterated derivatives in those coordinates. `adicCompletion_MC_completionIdeal` then shows that computing the contact ideal of the extended I using the completed derivations gives the extension of the geometric contact ideal, by compatibility of coordinate derivatives with completion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/FormalEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
