# Proof of holomorphy and nonvanishing in the strict tempered range

This module proves `Langlands.NormalizedIntertwining.TemperedStrictHolomorphyStatement`
(`TemperedStrictHolomorphy`) as the theorem `temperedStrictHolomorphy`. For a `p`-adic field
`F`, a unitary additive character `ψ`, its self-dual Haar measure `ν`, a block shape `B` of any
`N`, blocks `π_i` that are irreducible, admissible and tempered, a permutation `σ` of the blocks
and a parameter `s` with `Re(s_i - s_j) > 0` for every inversion `(i, j)` of `σ`:

- `N(σ, π, ·)` is holomorphic at `s`, that is, some normalized presentation
  (`IsNormalizedPresentation`) is regular at `s`;
- every value `A` of `N(σ, π, ·)` at `s` (`IsNormalizedValue`) is nonzero.

## Source

This is the strict case of C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §I.1, property (2), printed p. 607, with the hypothesis made only on
the inversions of `σ`. The route follows the paired Markdown of the statement: the unnormalized
operator is given by convergent integrals in this range (J.-L. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003),
Proposition IV.2.1). At each such parameter the integral is nonzero, by the supported-section
argument of the same paper, IV.1(10), which there shows that the rational family is nonzero by
evaluating a section supported near `P` at the identity. The Rankin–Selberg
factors of tempered pairs have no pole in `Re > 0` (H. Jacquet, I. Piatetski-Shapiro,
J. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math. 105 (1983), §8).

## Normalized presentations from unnormalized ones

The proof uses the Library module `NormalizedComposition`. For pair factors `L`, `e` and an
unnormalized presentation `P₁`, `normalizedScale L e P₁ h` is the presentation with denominator
`normalizingNumerator(t) · den₁(t)` and numerator `normalizingDenominator(t) • P₁.num t`
(`normalizedScale_denAt`, `normalizedScale_num`). The hypothesis `h` is a point where this
denominator is nonzero. `isNormalizedPresentation_normalizedScale` states that it is a
normalized presentation when `IsInversionPairFactors F ψ ν σ π L e` holds and `P₁` is a
self-dual unnormalized presentation.

## The proof of `temperedStrictHolomorphy`

Equip `F` with its canonical topology and the Borel σ-algebra, for which the self-dual measure
`ν` is an additive Haar measure.

1. **An unnormalized presentation `P₁` at `s`.** There is an unnormalized presentation `P₁` for
   `ν` that is regular at `s` and whose value at `s` is the intertwining integral.
   - For `N = m + 1` this is `exists_unnormalizedPresentation_tempered`
     (`TemperedPresentation`), which uses the tempered convergence region containing `s`.
   - For `N = 0` the Library's rank-zero presentation
     (`Unnormalized.exists_unnormalizedPresentation_zero`) works. Its defining property holds at
     every `s`, since a block shape of `0` has no blocks (`B.length ≤ N`), so the gap condition
     on the inversions is vacuous.
2. **Pair factors.** `inversionPairFactorsExistence` (the Library's proof of
   `InversionPairFactorsExistence`) gives `L`, `e` with `IsInversionPairFactors F ψ ν σ π L e`.
   By `normalizingFactors_ne_zero_of_tempered` (`TemperedNormalizingFactors`), both
   `normalizingNumerator T σ L s` and `normalizingDenominator T σ L e s` are nonzero.
3. **Holomorphy.** `normalizedScale L e P₁` is a normalized presentation
   (`isNormalizedPresentation_normalizedScale`). Its denominator at `s` is
   `normalizingNumerator(s) · den₁(s) ≠ 0`, so it is regular at `s`.
4. **Nonvanishing.** Let `A` be a value at `s`: `A = den'(s)⁻¹ • P'.num s` for a normalized
   presentation `P'` regular at `s`, with witnesses `L'`, `e'`, `P₀'`. The value `P₁.value s` is
   the intertwining integral, so it is nonzero by `intertwiningIntegral_ne_zero`
   (`TemperedNonvanishing`, using irreducibility of the blocks). The defining identity of `P'`,
   rewritten through the regular functions of `L'`, `e'`, is the relation required by
   `num_ne_zero_of_relation` (`TemperedValueComparison`). The scalar
   `normalizingDenominator T σ L' e' s` is nonzero by `normalizingFactors_ne_zero_of_tempered`
   applied to `L'`, `e'`. Hence `P'.num s ≠ 0`. The comparison does not need `L' = L` or
   `P₀' = P₁`: the identity theorem compares `P'` with `P₁` through the common convergence region
   of `P₀'` and `P₁`. Since `den'(s) ≠ 0`, `A = den'(s)⁻¹ • P'.num s ≠ 0`.
