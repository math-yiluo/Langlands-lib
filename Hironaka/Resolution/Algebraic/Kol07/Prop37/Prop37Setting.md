# The setting of Proposition 37: the affine cover of a triple as one smooth surjection

Module `Hironaka.Resolution.Algebraic.Kol07.Prop37.Prop37Setting`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple T = (X, I, E), let X′ be the disjoint union of its finite affine cover and g : X′ → X the induced map. `Triple.isAffine_coverScheme` proves that X′ is affine, while `smoothOfRelativeDimension_zero_coverDesc` and `surjective_coverDesc` give relative dimension zero and surjectivity; X′ and X″ are smooth over k of the relative dimension of X (`exists_smoothOfRelativeDimension_coverScheme`, `exists_smoothOfRelativeDimension_coverPair`). Affineness of X′ and separatedness of X over the field make g affine, so `isAffine_coverPair` gives affineness of X″ = X′ ×ₓ X′. Its projections τ₁, τ₂ are smooth surjections by base change of g. `MarkedTriple.closedUnderSigma_isAffineScheme` records that affine marked triples are closed under finite disjoint unions.

Over a perfect field, `Triple.coverTriple` pulls the ideal and boundary to X′, and `Triple.coverPairTriple` pulls them further to X″. The kernel-pair identity makes this the pullback triple along either projection. `Triple.exists_prop37Setting` packages these affine triples and maps; `MarkedTriple.exists_prop37Setting` carries the original mark unchanged. These are the cover data for Kollár’s Proposition 37, not descent of a sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Prop37/Prop37Setting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
