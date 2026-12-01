# The compact-support Euler characteristic of a Weil complex

The module `Langlands.Correspondence.Laumon.WeilCompactEuler` defines Euler characteristics of
Weil complexes (in `AlgebraicGeometry.WeilComplex`) and proves that they are additive. Throughout,
`k₀` is a finite field, `l` is a prime with `ringChar k₀ ≠ l`, and coefficients are in
`PadicAlgCl l`, an algebraic closure of `ℚ_l`.

## Definitions

| Lean name | Meaning |
| --- | --- |
| `cohomologyEulerCharacteristic M` | `Σ_n (-1)ⁿ dim Hⁿ(Spec k̄, M)` for a Weil complex `M` on `Spec k₀`, where `Hⁿ` is `M.cohomologyFrobeniusModule n` |
| `compactEulerCharacteristic K` | `χ_c(X_k̄, K) = Σ_n (-1)ⁿ dim H^n_c(X_k̄, K)` for a Weil complex `K` on a separated `k₀`-scheme `X` of finite type, where `H^n_c` is `K.compactlySupportedCohomology n` |

Both are `finsum`s over `n : ℤ`. The module proves that the summands are nonzero for only finitely
many `n`: `finite_support_finrank_cohomologyFrobeniusModule` uses the bounds of `M`, and
`finite_support_finrank_compactlySupportedCohomology` uses
`exists_subsingleton_compactlySupportedCohomology`. `compactlySupportedCohomology n` is
by definition the global sections of the `n`-th cohomology sheaf of `Ra_! K` on `Spec k₀`, for
the structure morphism `a : X → Spec k₀`. So
`compactEulerCharacteristic_eq_cohomologyEulerCharacteristic` (`χ_c(X, K) = χ(Spec k₀, Ra_! K)`)
holds by `rfl`.

## Results

- `finsum_negOnePow_finrank_of_exact` (root namespace) is linear algebra. For a long exact
  sequence `⋯ → V₁ⁿ → V₂ⁿ → V₃ⁿ → V₁ⁿ⁺¹ → ⋯` of finite-dimensional vector spaces in which only
  finitely many `V₂ⁿ` and `V₃ⁿ` are nonzero,
  `Σ (-1)ⁿ dim V₂ⁿ = Σ (-1)ⁿ dim V₁ⁿ + Σ (-1)ⁿ dim V₃ⁿ`. The proof writes each dimension as a sum
  of two ranks of the maps by rank–nullity and exactness, and shifts the index of the `V₁`
  sum by one.
- `cohomologyEulerCharacteristic_of_distTriang` and `compactEulerCharacteristic_of_distTriang`
  give additivity along a distinguished triangle `K₁ → K₂ → K₃ → K₁[1]`:
  `χ(K₂) = χ(K₁) + χ(K₃)`. Both apply the previous lemma to the long exact cohomology sequence
  (`exact_cohomologyMap`, `exact_cohomologyδ_left/right`; for compact support,
  `exact_compactlySupportedCohomologyMap` and `exact_compactlySupportedCohomologyδ_left/right`).
- `compactEulerCharacteristic_congr`: isomorphic complexes have the same `χ_c`.
  `compactEulerCharacteristic_eq_zero_of_isZero`: a zero complex has `χ_c = 0`.
- `compactEulerCharacteristic_shift`: `χ_c(K[a]) = (-1)^a χ_c(K)`. It follows from
  `compactlySupportedCohomologyShiftEquiv`, `H^n_c(K[a]) ≅ H^{a+n}_c(K)`, by reindexing.
- `compactEulerCharacteristic_eq_finsum_homologySheaf` is dévissage:
  `χ_c(K) = Σ_i (-1)^i χ_c(𝓗^i K)`. Here `𝓗^i K` is the `i`-th cohomology sheaf (`homologySheaf
  i`) placed in degree `0` (`WeilSheaf.toComplex`). The proof shows, by induction on `n : ℕ`, that
  the formula holds for every `a : ℤ` and every `K` with `t.IsGE K a` and `t.IsLE K (a + n - 1)`,
  that is, with cohomology sheaves in the interval `[a, a + n - 1]` of `n` degrees, for the
  canonical t-structure `t = tStructure`. A Weil complex is bounded, so it lies in such an
  interval.
  - If `n = 0`, then `K` is in degrees `≥ a` and `≤ a - 1`, so `K = 0` and both sides vanish.
  - Step from `n` to `n + 1`: `K` has bounds `[a, a + n]`. Truncate at `a + n - 1` and `a + n`:
    the triangle `τ_{≤ a+n-1} K → K → τ_{≥ a+n} K →` (`triangleLEGE`) gives
    `χ_c(K) = χ_c(τ_{≤ a+n-1} K) + χ_c(τ_{≥ a+n} K)`. The lower object `τ_{≤ a+n-1} K` has bounds
    `[a, a + n - 1]`, so the induction hypothesis applies to it. The upper object
    `τ_{≥ a+n} K` is concentrated in degree `a + n`, hence isomorphic to its cohomology sheaf
    `𝓗^{a+n}(τ_{≥ a+n} K)` placed in degree `a + n`
    (`nonempty_iso_shift_toComplex_homologySheaf`). The shift formula then gives
    `χ_c(τ_{≥ a+n} K) = (-1)^{a+n} χ_c(𝓗^{a+n}(τ_{≥ a+n} K)) = Σ_i (-1)^i χ_c(𝓗^i(τ_{≥ a+n} K))`.
    Finally, compare degree by degree. For `i < a + n`, `𝓗^i K ≅ 𝓗^i(τ_{≤ a+n-1} K)`
    (`DerivedCategory.isIso_homologyMap_mor₁`) and `𝓗^i(τ_{≥ a+n} K) = 0`. For `i ≥ a + n`,
    `𝓗^i K ≅ 𝓗^i(τ_{≥ a+n} K)` (`DerivedCategory.isIso_homologyMap_mor₂`) and
    `𝓗^i(τ_{≤ a+n-1} K) = 0`. Hence
    `χ_c(𝓗^i K) = χ_c(𝓗^i(τ_{≤ a+n-1} K)) + χ_c(𝓗^i(τ_{≥ a+n} K))` for every `i`, and summing
    over `i` gives the formula for `K`.

  The helper lemmas `isZero_homologySheaf_of_isGE` and `isZero_homologySheaf_of_isLE` give the
  vanishing of cohomology sheaves outside the bounds, and
  `finite_support_compactEulerCharacteristic_homologySheaf` shows that the sum over `i` is
  finite.

The module removes the instance `WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as
the modules defining Weil complexes do. Weil complexes use the derived category of
`HasDerivedCategory.ofIsGrothendieckAbelian`.

## Sources

- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`,
  SHA-256 `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`: §4, printed p. 136.
  The proof there uses the additivity of both sides of the formula; this module proves the
  additivity of the left side, the Euler characteristic, for Weil complexes.

The Euler characteristic is defined here as the alternating sum of the dimensions of the
compactly supported cohomology groups. Its expansion `χ_c(K) = Σ_i (-1)^i χ_c(𝓗^i K)` along
the cohomology sheaves is the dévissage theorem proved in this module, not a definition. The
linear algebra lemma and the dévissage are standard arguments.
