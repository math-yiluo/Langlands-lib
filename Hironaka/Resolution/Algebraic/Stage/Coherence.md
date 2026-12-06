# Coherence and cross-dimensional functoriality of the tower

Module `Hironaka.Resolution.Algebraic.Stage.Coherence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `n′ ≤ n`, `tower_bo_coherent` and `tower_bmo_coherent` identify the sequences of stages `n` and `n′` on a triple admitted by the smaller bound, with the same order or mark. `tower_coherent_aux` proves both together: the marked agreement for the preceding stages gives ordinary agreement by congruence of [Kol07, Theorem 103]; agreement of the ordinary assignments at every order then gives marked agreement. If the smaller bound is zero, both sequences are empty independently of the base stage.

`tower_bo_pullback_of_surjective` and `tower_bmo_pullback_of_surjective` first transport to the common larger stage, then apply smooth surjective functoriality. Their `pullback_eraseEmpty` counterparts cover a general smooth pullback and erase the centers that become empty. Both triples must satisfy their stated stage classes and form a pullback pair.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Coherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
