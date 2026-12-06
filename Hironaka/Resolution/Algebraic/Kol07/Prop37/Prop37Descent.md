# Descent of blow-up sequences along an open cover: the recursion of the proof of Proposition 37

Module `Hironaka.Resolution.Algebraic.Kol07.Prop37.Prop37Descent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`exists_pullback_eq_of_agreeOnOverlaps` glues blow-up sequences given on a jointly surjective family of open immersions when their pullbacks to every pairwise fiber product agree. The overlap equalities force equal lengths, even over an empty overlap, since the structural pullback preserves length. Induction glues the first center by ideal-sheaf descent and applies the same argument to the tails on the induced open cover of the first blow-up.

For the coproduct g of a triple’s finite affine cover, `Triple.comap_coverFst_eq_comap_coverSnd_iff` and `Triple.pullback_coverFst_eq_pullback_coverSnd_iff` identify equal pullbacks to its kernel pair with pairwise compatibility on cover members. `Triple.exists_comap_coverDesc_eq` and `Triple.exists_pullback_coverDesc_eq` descend an ideal sheaf and a sequence, respectively; the corresponding injectivity lemmas give uniqueness. When there are no cover members, the sequence descends along the isomorphism between the empty schemes.

Over a perfect field, `OrderSeqAssignment.pullback_coverFst_eq_pullback_coverSnd` and its `OrderGeSeqAssignment` analogue supply kernel-pair compatibility for affine assignments commuting with smooth surjections. They compare both pullbacks with the assigned sequence on the affine kernel-pair triple. The gluing results here concern underlying sequences, not their order conditions; the one condition descended here is the absence of empty centres, `NoEmptyCenters.of_pullback`: if the pullback of a sequence along any morphism has no centre equal to the unit ideal, neither has the sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Prop37/Prop37Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
