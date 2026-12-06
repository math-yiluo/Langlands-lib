# Tuning of ideals, I: Kollár's Theorem 100

Module `Hironaka.Resolution.Algebraic.Tuning.Assemble`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.W_two_eq` identifies the coefficient ideal at `m = s = 2` with `I + D(I)²`. Every generating product has weight `2e₀ + e₁ ≥ 2` and is contained in one of those two summands; the exponent vectors `(1, 0, 0)` and `(0, 2, 0)` give the reverse inclusions.

Over a characteristic-zero field on a scheme smooth of relative dimension `n`, `tuning_iff` gives [Kol07, Theorem 100]: for `maxOrd I = m`, `s ≥ 1` and `I^s ⊆ J ⊆ W_(ms)(I)`, a sequence has order at least `m` for `I` exactly when it has order at least `ms` for `J`, with the same boundary. The forward direction uses the upper inclusion and the transform bound for the coefficient ideal; the reverse uses the lower inclusion and the marked transform of a power. The hypothesis `maxOrd I = m` is kept as in Kollár's statement but is not used by the proof. `tuning_iff_pow` and `tuning_iff_W` specialize to the two endpoints `J = I^s` and `J = W_(ms)(I)`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Assemble.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
