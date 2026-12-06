# The order of an ideal in a local ring

Module `Hironaka.Algebra.Local.Order`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an ideal I in a local ring (R, 𝔪), the order `IsLocalRing.ord` I takes values in ℕ∞, and `IsLocalRing.le_ord_iff` characterizes it: r ≤ ord I if and only if I ⊆ 𝔪ʳ. The element order `IsLocalRing.ordElem` f is the order of (f); f ∈ 𝔪ʳ if and only if r ≤ ord f, and ord f = 1 if and only if f ∈ 𝔪 ∖ 𝔪². The order of an ideal is the infimum of the orders of its elements or of any generating set (`ord_eq_iInf`, `ord_span`), attained by a generator when the set is finite and nonempty (`exists_ord_span_eq_ordElem`). The unit ideal has order 0 and is the only such ideal, and the zero ideal has order ⊤; for a Noetherian local ring, `ord_eq_top_iff` identifies infinite order with the zero ideal by Krull's intersection theorem. The order of I along a prime P is defined by `IsLocalRing.ordAlong` as the order of IR_P ([Kol07, Definition 47]).

The order reverses inclusion (`ord_anti`), takes sums to minima (`ord_sup`), satisfies ord(IJ) ≥ ord I + ord J (`le_ord_mul`) and ord(I^c) ≥ c·ord I (`le_ord_pow`), and does not drop under extension along a local homomorphism (`ord_le_ord_map`). In the Noetherian case, `ord_pow_of_ordElem_mul` and `ord_span_singleton_mul_of_ordElem_mul` give ord(I^c) = c·ord I for c ≥ 1 and ord((f)I) = ord f + ord I under the explicit hypothesis that element orders add under multiplication. They choose a generator of least order and use its power, or its product with f, for the reverse inequality. These are the local forms of the properties of the cosupport of marked ideals in [Kol07, Definition 59].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Order.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
