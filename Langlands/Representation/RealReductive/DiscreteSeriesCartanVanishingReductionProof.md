# Part (a) of the discrete series characters on a compact Cartan subgroup implies the first half of part (b)

`Langlands.RealReductive.discreteSeriesCartanVanishingReduction R` proves
`DiscreteSeriesCartanVanishingReductionStatement R` (module
`DiscreteSeriesCartanCharacterReductionStatement`), for every linear real reductive group `R`
and at the universes `u`, `v`, `w`:

`DiscreteSeriesCartanExpansionStatement R` (part (a) of `DiscreteSeriesCartanCharacterStatement`,
the expansion `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η₁)`) implies
`DiscreteSeriesCartanVanishingStatement R` (the first half of part (b): a genuine character `η`
of the ρ-cover with `η = n₀ · η` for some `n₀` in the normalizer of `B` with
`ε_I(P, n₀ · P) = −1` has coefficient `0` in `Δ Θ`).

This is the deduction of the vanishing from the expansion in Harish-Chandra (1966), §41, Theorem
16, and Knapp (1986), Theorem 12.26 (b), as cited in the statement module. The module proves
neither part (a) nor the second half of part (b).

## Auxiliary results

- `sum_filter_eq_zero_of_involution`: if a bijection `σ` of a finite index set, with inverse `τ`,
  maps the indices `i` with `χ i = η` to such indices (in both directions) and satisfies
  `ε(σ i) = −ε(i)`, then `Σ_{χ i = η} ε(i) = 0`.
- `isRhoCoverCoefficient_zero_of_sum`: if `Δ Θ = c Σ_i ε(i) χ_i` on the regular points of the
  ρ-cover, for finitely many continuous characters `χ_i`, and the `ε(i)` with `χ_i = η` sum to
  `0`, then `η` has coefficient `0` in `Δ Θ` (`IsRhoCoverCoefficient 𝔥 P Θ η 0`).

## Proof

`sum_filter_eq_zero_of_involution`: reindexing the sum by `σ` gives
`S = Σ_{χ i = η} ε(σ i) = −S`, so `S = 0`.

`isRhoCoverCoefficient_zero_of_sum`: group the indices by the value of `χ_i`. The indices with
`χ_i = η` contribute `c (Σ_{χ i = η} ε(i)) η = 0`; the others give
`Σ_{η' ∈ s} (c Σ_{χ i = η'} ε(i)) η'` over the finite set `s` of values of `χ` other than `η`,
whose elements are continuous. This is the required decomposition with coefficient `0` at `η`.

`discreteSeriesCartanVanishingReduction`: apply part (a) to the given `δ` and `Θ`. It provides a
continuous genuine character `η₁`, a constant `c` and functions `η_w`, `ε(w)` on the Weyl group
`W = W(⁰G, B) = cartanWeylGroup 𝔥` with `Δ Θ = c Σ_w ε(w) η_w` on the regular points, where at
the class of `n` the function `η_w` is the translate `n · η₁` and `ε(w) = ε_I(P, n · P)`. The
group `W` is finite (`finite_cartanWeylGroup_of_thetaStable`, module `CartanWeylFinite`), so the
finite sum is an ordinary sum. The results of the module `RhoCoverWeylTranslate` then give:

- For a representative `n_w` of `w`, `η_w = η₁ ∘ rhoCoverWeylHom n_w` (`rhoCoverWeylTranslate_eq`);
  this is a continuous character `χ_w`, since `rhoCoverWeylHom n_w` is a continuous
  homomorphism.
- `χ_{n w} = χ_w ∘ rhoCoverWeylHom n` for `n` in the normalizer (`rhoCoverWeylHom_mul`).
- The hypothesis `η = n₀ · η` reads `η ∘ rhoCoverWeylHom n₀ = η`; composing with
  `rhoCoverWeylHom n₀⁻¹` (`rhoCoverWeylHom_mul`, `rhoCoverWeylHom_one`) gives
  `η ∘ rhoCoverWeylHom n₀⁻¹ = η`.
- `ε(n₀ w) = ε_I(P, n₀ · P) ε(w) = −ε(w)` (`imaginarySignature_image_mul`).

So left multiplication by `n₀` on `W`, with inverse left multiplication by `n₀⁻¹`, preserves the
condition `χ_w = η` in both directions and changes the sign of `ε`. By
`sum_filter_eq_zero_of_involution`, `Σ_{χ_w = η} ε(w) = 0`, and
`isRhoCoverCoefficient_zero_of_sum` gives coefficient `0` for `η`.
