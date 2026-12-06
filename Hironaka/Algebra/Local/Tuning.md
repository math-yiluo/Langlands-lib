# Maximal coefficient ideals

Module `Hironaka.Algebra.Local.Tuning`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In a regular local ring R containing ℚ, with regular coordinates and derivative ideals Dʲ, the maximal coefficient ideal `RegularCoords.W` of order s is

Wₛ(I) = ∑_(∑ⱼ₌₀ᵐ (m−j)eⱼ ≥ s) ∏ⱼ₌₀ᵐ (DʲI)^(eⱼ).

The weight in `wt` is additive, so WₛWₜ ⊆ Wₛ₊ₜ. The ideals decrease with s and W₀ = R. For m ≥ 1, `W_one` identifies W₁ with MCₘ(I) = Dᵐ⁻¹I. The parameter m (Kollár's max-ord I) is an explicit argument; from here on every result assumes m ≥ 1.

By Leibniz a derivative loses at most one unit of weight. For ord(I) ≤ m, `D_W_succ` gives the equality D(Wₛ₊₁) = Wₛ: when the order is less than m, every Wₛ(I) is the unit ideal; when it equals m, an element in MCₘ(I) with unit derivative gives the reverse containment, xˢ⁻ᵗWₜ(I) ⊆ D(Wₛ₊₁(I)) by induction on t with the Leibniz rule. Thus `Dpow_W` lowers the index by i for i ≤ s. For s ≥ 1, `le_ord_W_iff` identifies the cosupport tests s ≤ ord Wₛ(I) and m ≤ ord I. At order m, `ord_W` gives order s. At order at most m and for s ≥ 1, `MC_W` gives MCₛ(Wₛ(I)) = MCₘ(I) and `isMCInvariant_W` gives MC-invariance of Wₛ(I) at mark s.

Let Lₘ = lcm(2, …, m). For t ≥ (m−1)Lₘ, `W_mul_W_eq` gives WₛWₜ = Wₛ₊ₜ for s = rLₘ. The proof splits off exact weight rLₘ from each product of sufficient weight, grouping each positive-weight exponent into blocks of weight Lₘ. This yields the power equality W_(rLₘ)(I)ʲ = W_(jrLₘ)(I), `W_pow`, for r ≥ m − 1. With ord(I) ≤ m, that power equality and the derivative rule give `isDBalanced_W` at mark rLₘ.

## References

[Kol07, Definition 98, Proposition 99 and Claim 99.9].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Tuning.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
