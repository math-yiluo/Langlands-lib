# Theorem 92 with an affine étale neighbourhood

Module `Hironaka.Resolution.Algebraic.MaximalContact.EtaleEquivAffine`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a quasi-compact scheme smooth of fixed relative dimension over a characteristic-zero field, `exists_etaleEquiv_isAffine` produces an `EtaleEquiv` whose common source is affine. The mark is positive, I satisfies `IsMCInvariant`, H and H′ satisfy `IsMaximalContact`, and adjoining either one to E separately gives a simple-normal-crossings family.

At each closed point of the order-≥m locus the proof takes an étale neighborhood pair and shrinks its common source to an affine open satisfying the same four conditions. `conditions_restrict_of_le` justifies this shrinking by composing inverse images and restricting agreement, using étale pullback of the maximal-contact ideal. The cosupport is closed and quasi-compact, so finitely many such opens suffice for both families of images. Their disjoint union, which is affine, is the common étale source.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/EtaleEquivAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
