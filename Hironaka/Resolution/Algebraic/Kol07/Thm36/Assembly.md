# Independence of the embedding

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Assembly`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For two admissible embeddings of the same scheme over a characteristic-zero field, `BR_affine_indep` gives equality of the restricted, truncated blow-up sequences before erasing empty steps. Admissibility specifies closed embeddings over the field into affine ambient triples with empty boundary and ideal equal to the embedding kernel.

The proof embeds each affine ambient scheme into affine space over k (`exists_closedImmersion_affineSpace_of_isAffine`: an affine scheme locally of finite type over k is a closed subscheme of some 𝔸^N over k) and compares its sequence with the pushed ideal there (`BR_affine_eq_affineSpaceTriple`), using the commutation of `BP` with closed embeddings. `BR_affine_stabilizeFst` and `BR_affine_stabilizeSnd` pass to the two coordinate inclusions into a combined affine space. The automorphism of Kollár’s Lemma 39 conjugates the two stabilized embeddings; it pulls one kernel ideal to the other, and `BR_affine_conj` transports the sequence, using the commutation of `BP` with smooth surjections. `BR_affine'_eq` then identifies the choice-based sequence `BR_affine'` with the sequence constructed from any admissible embedding. `emptiedTriple` and `BP_emptiedTriple` allow replacement of an empty-index boundary by the standard empty family without changing principalization.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
