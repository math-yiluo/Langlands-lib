# Disjoint unions of triples and the domain of a blow-up sequence functor

Module `Hironaka.Scheme.BlowUpSequence.DisjointUnion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For triples, `IsSigmaOf.isIso_sigmaDesc` identifies the displayed sum scheme with the coproduct of the summands by the colimit property. The inclusions are open immersions, their images cover, and distinct images are disjoint. `isSigmaOf_single` gives the singleton case. `closedUnderSigma_isAffine` uses affineness of finite coproducts of affines; `closedUnderSigma_maxOrd_le` checks the order bound pointwise by pulling back to the summand containing the point. The closure predicates are for finite nonempty coproducts carrying the prescribed ideal and boundary restrictions. For marked triples, `closedUnderSigma_of_triple` lifts ordinary conditions and `closedUnderSigma_m_eq` preserves a fixed mark using nonemptiness and equality of the summand marks with the total mark. Both kinds of closure are stable under conjunction.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/DisjointUnion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
