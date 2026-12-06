# The order-reduction functor `BO_{n,m}`: its class, its data and the tuned triple

Module `Hironaka.Resolution.Algebraic.OrderReduction.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Triple.BOClass n m` requires positive m, smooth relative dimension at most n and maximum ideal order at most m. `BOData n m` supplies an exact-order-m sequence assignment over each characteristic-zero field, with the final weak transform of order strictly below m. It requires compatibility with smooth morphisms and field change. `BOData.ext` compares packages by their assigned sequences, since the remaining fields are propositions.

`Triple.tuned T m hm` is Step 1 of [Kol07, Theorem 103]: the triple (X, W(I), E), where W(I) is the maximal coefficient ideal `W` of I with mark m at the exponent s(m) = `tuningParam m`. It is Kollár's W(I) only when max-ord I = m, the only case in which it is used. It is a triple by `isNonzeroEverywhere_W`: on a smooth scheme, for m ≥ 1, W contains I^s, which is nonzero at every stalk when I is, since the stalks are regular local rings, hence domains. `OrderSeqAssignment.ofTunedClass`, from an assignment B of order s(m), assigns B of the tuned triple when the maximum order equals m, and the empty sequence otherwise. It requires a positive mark and membership of the tuned input in the supplied assignment's domain in the equality case. That the result has order m is [Kol07, Corollary 101] (`Hironaka.BD.isOrderSeq_iff_tuned`, from another file), and no empty centers are introduced. `ofTuned` specializes this construction to `BOClass n m`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
