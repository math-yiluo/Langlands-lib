# Uniqueness of values of normalized and restricted families

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness`,
namespace `Langlands.NormalizedIntertwining.Archimedean`. `F = ℝ` or `ℂ`, `S` an archimedean
parameter system (`ParameterSystem`).

## Entire functions

- `differentiable_finset_prod_apply`: a finite product of differentiable functions is
  differentiable, as a function of the variable.
- `exists_prod_ne_zero`: a finite product of entire functions on `ℂ^ι`, each nonzero somewhere,
  is nonzero somewhere. Each factor is nonzero on a dense open set
  (`dense_ne_zero_of_differentiable`), and a dense open set meets a dense set.
- `exists_normalizingNumerator_ne_zero_of_entire`: the numerator `normalizingNumerator S σ ds`
  of the normalizing factor is nonzero somewhere. Each factor
  `(S.pairL …).denominator (1 + s_i - s_j)`, for an inversion `i < j`, takes every value of
  the entire function `(S.pairL …).denominator`, which is nonzero somewhere
  (`ReciprocalEntire.nonzero`).

## Normalizing factors and parameters

- `normalizingFactors_eq_of_perm`: suppose the pair `L`- and `ε`-factors of `S` do not depend on
  the order of the blocks. If `ds i` is a permutation of `ds' i` for every block, then the
  normalizing numerators and denominators of `ds` and `ds'` coincide.
- `complex_normalizingFactors_eq`: over `ℂ`, for irreducible admissible blocks, any two families
  of Langlands parameters give the same normalizing factors (`complexLanglandsParameter_perm`,
  `complexPairLFactor_perm`, `complexPairEpsilon_perm`).

## Two normalized presentations

`normalizedPresentation_cross_eq_of_factors_eq`: suppose the `ε`-factors of `S` for `ψ_a` are
entire, and the normalizing factors of `σ` and `π` do not depend on the choice of block
parameters. Then two normalized presentations `P` and `Q` of `N(σ, π, ·)` satisfy
`Q.den s • P.num s = P.den s • Q.num s` for every `s`. Proof: replace the unnormalized
presentation of `Q` by that of `P` (`normalization_cleared_eq_of_unnormalized`), so that with
`N` the normalizing numerator and `U` the unnormalized presentation,
`U.den • ((N · Q.den) • P.num) = U.den • ((N · P.den) • Q.num)`. Cancel `U.den`
(`MeromorphicFamily.weighted_num_eq_of_den_smul_eq`). Then cancel `N` on the nonempty open set
where it does not vanish (`MeromorphicFamily.weighted_num_eq_of_nonempty_open`,
`exists_normalizingNumerator_ne_zero_of_entire`).

## Values of a restricted family

`restrictedPresentation_value_eq`: let `θ₀` be an entire parameter map. Let `P₀` be a
presentation whose cleared numerators agree with those of every presentation with property
`IsP` (`P'.den s • P₀.num s = P₀.den s • P'.num s`). If `P₀` is regular at `θ₀ t`, then every
value at `t` of the family restricted along `θ₀` (`IsRestrictedPresentation IsP θ₀`) is
`P₀.value (θ₀ t)`. Proof: such a value comes from a presentation `Q` restricted from some
`P'` with property `IsP`. On the dense open set where `P'.den ∘ θ₀` does not vanish,
`Q` and the pullback of `P₀` have equal cleared numerators. The identity theorem
(`weighted_num_eq_of_nonempty_open`) extends this to every point, in particular to `t`, where
both denominators are nonzero.

## Source

Mœglin–Waldspurger (1989), §I.1, p. 607: the normalized operator `N(σ, π, s)` is
`r(σ, π, s)⁻¹ M(σ, π, s)`, with `r` built from the Langlands parameters of the blocks. Its
values are determined by the operator once the parameters are, which is the uniqueness of
Langlands parameters (Knapp 1994, Theorem 1 (c), p. 400, for `GL_n(ℝ)`, and Theorem 4 (c),
p. 405, for `GL_n(ℂ)`).
