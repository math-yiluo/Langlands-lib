# Transport of the restricted centres between two smooth closed points

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.SmoothPointTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, let `emb` be a closed immersion over the field from a locally finite-type scheme X into the ambient of a triple `TA`, with `emb.ker = TA.I` and empty boundary. Assume the smooth locus of X has one smooth relative dimension. For a triple-to-sequence assignment F compatible with smooth surjective pullback from `TA`, `restrictedCenterHasPointOver_iff_of_mem_smoothLocus` proves that each restricted center of `(F TA).take j` has a point over one closed smooth point of X exactly when it has a point over any other.

The proof removes the image of the nonsmooth locus from the ambient and constructs a two-point étale pair there with equal inverse-image ideals. Transport across the pair compares the two center incidences. `not_restrictedCenterHasPointOver_of_mem_smoothLocus_of_exists` deduces that if some point of the smooth locus has no restricted center over it, then no point of the smooth locus has one. It uses the closedness of the union of center images and the Jacobson property of X: if that union both meets and misses the smooth locus, there are closed smooth witnesses on both sides, a contradiction.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/SmoothPointTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
