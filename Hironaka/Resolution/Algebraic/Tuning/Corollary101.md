# Tuning of ideals, II: Kollár's Corollary 101

Module `Hironaka.Resolution.Algebraic.Tuning.Corollary101`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let `X` be smooth of fixed relative dimension over a characteristic-zero field, and let `maxOrd I = m ≥ 1`. `isMCInvariant_W` gives maximal-contact invariance of `W_s(I)` for `s ≥ 1`; `isDBalanced_W` gives derivative balance at `s = r · Lcm m` when `r ≥ m − 1`. Here `Lcm m` is the least common multiple of the positive integers up to `m`. These ideal containments are checked in coordinates at closed stalks and globalized. `ord_W_of_isClosed` bounds the tuned order by `s` with equality where the original order is `m`; `maxOrd_W` obtains the global equality by specialization to closed points.

`Hironaka.Sequence.tuning_iff_W_of_dvd` gives the same admissible sequences with unchanged boundary for any positive multiple `s` of `m`. `tuning_iff_E` and the packaged `corollary101` take `s = r · Lcm m`, which is divisible by `m`; `corollary101` combines the equivalence of admissible sequences with both ideal properties, assuming an SNC boundary and `r ≥ max(m − 1, 1)`. These equivalences compare allowable blowup sequences, not the two transformed ideals. `isOrderGeSeq_iff_empty_and_hasSncWith` splits the order condition with boundary `E` into the condition for the empty family and simple normal crossings of each centre with the total transform of `E`.

## Watch for

The hypothesis `r ≥ 1` is not in Kollár's statement: for `m = 1`, `r = 0` one has `s = 0`, `W_0(I) = 𝒪_X`, and the equivalence fails. The SNC hypothesis on `E` in `corollary101`, and `r ≥ m − 1` in `tuning_iff_E`, are kept as printed but not used by the proofs.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Corollary101.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
