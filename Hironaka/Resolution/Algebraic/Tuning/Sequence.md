# Theorem 100, the direction `⟹`: along a blow-up sequence

Module `Hironaka.Resolution.Algebraic.Tuning.Sequence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let `S` have order at least `m` for `(X, I, m, E)`, with `X` smooth of fixed relative dimension over a characteristic-zero field. At every stage, `markedTransformSeq_W_le` places the marked transform of `W_s(I)` inside the coefficient ideal `W_s` of the marked transform of `I`, with the original tuning weights `m − j`. Induction on the blowups combines the one-step inclusion with monotonicity on the tail. `markedTransformSeq_le_W` allows any starting `J ⊆ W_s(I)`.

`le_ord_W_of_le_ord` shows that order at least `m` at a point implies order at least `s` for the coefficient ideal: each generating product has order at least its weight, from the derivative bounds and the order inequality for products. Applied at each center with `J ⊆ W_(ms)(I)`, this proves `tuning_mp`, the forward implication of [Kol07, Theorem 100]. It preserves the centers and their boundary conditions; the transform comparison is an inclusion, not equality.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Sequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
