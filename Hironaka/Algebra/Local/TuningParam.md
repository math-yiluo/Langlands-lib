# The tuning parameter

Module `Hironaka.Algebra.Local.TuningParam`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Write Lₘ = lcm(2, …, m), with empty least common multiple one. The parameter `tuningParam` is s(m) = max(m−1, 1)·Lₘ, so it is positive and satisfies the divisibility and lower-bound conditions for D-balance. For a regular local ℚ-algebra with regular coordinates, m ≥ 1 and ord I ≤ m, `isDBalanced_W_tuningParam` and `isMCInvariant_W_tuningParam` prove both properties for W_(s(m))(I) at mark s(m). If the order of I is exactly m, `ord_W_tuningParam` gives order s(m).

The alternative s = m! is proved D-balanced for m = 1, 2 or m ≥ 6 under the same order bound (`isDBalanced_W_factorial`). The least common multiple divides m!. For m ≥ 6, `mul_Lcm_le_factorial` proves mLₘ ≤ m! by induction with two consecutive cases: at a composite successor its smallest prime factor already divides the previous least common multiple; at a prime successor the preceding even integer supplies a common factor at the previous step. It gives Kollár's bound (m−1)Lₘ ≤ m! (`sub_one_mul_Lcm_le_factorial`), hence m! = rLₘ with r ≥ m − 1 for m ∈ {1, 2} or m ≥ 6 (`exists_factorial_eq_mul_Lcm`), which is what the factorial theorem uses. The cases m = 3, 4, 5 are not included.

## References

[Kol07, Proposition 99 and Aside 99.10].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/TuningParam.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
