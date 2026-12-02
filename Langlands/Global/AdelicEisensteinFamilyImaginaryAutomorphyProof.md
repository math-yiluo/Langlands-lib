# Automorphy of continued Eisenstein families at points of holomorphy

`eisensteinFamilyImaginaryAutomorphy` proves `EisensteinFamilyImaginaryAutomorphyStatement` from
`Langlands.Global.AdelicEisensteinConstantTermPartsPremises`. Under its group and compactness
hypotheses, take square-integrable forms `v_l` on a standard parabolic `P = P_J` and entire scalar
functions `b_l` on `𝔞_{P,ℂ}^*`. Suppose `E` is meromorphic in coordinates with domain of
holomorphy `DE` at every adelic point and equals `∑_l b_l(λ) E_P(v_l, λ)` on an `R`-regular
chamber. Then `E(i x)` is an automorphic form on `G(F) \ G(𝔸)` for every real parameter `x` with
`i x ∈ DE`.

The lemma `standardEisensteinFamily_isAutomorphicFunctionOn` proves automorphy at every
`λ ∈ DE`. The local lift argument applies even if some summands have poles there, since
holomorphy of `E` suffices to remove the common denominator.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234. Theorem 2.3(1), p. 191, gives meromorphic continuation with
  values in a space of functions of uniform moderate growth and automorphy at each regular
  point. The corollary in §8.6, p. 226, gives the local Fréchet-valued continuation, and §3.1,
  p. 192, sets out weak holomorphy and meromorphy. The Library proves the continuation as
  `eisensteinMeromorphicContinuation`. [Journal article](https://doi.org/10.1090/jams/1020)
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), pp. 309–331. The imaginary-parameter conclusion supplies the automorphy
  needed for (12), (13) and Corollary 2 in §6, pp. 322–323. Proposition 6, p. 329, gives
  holomorphy of the individual Eisenstein series on the imaginary axis.

## The proof

`isAutomorphicOn_top_iff` rewrites automorphy for the full standard index as
`IsAutomorphicFunctionOn` for the rational subgroup `G(F)`.
`exists_positiveMatrixEmbedding_of_isClosedSubgroup` replaces the closed matrix representation
`rho` by one of positive size with the same automorphic functions. The proof transports the
automorphy of the `v_l` (the first component of `IsSquareIntegrableInducedForm`) and the
conclusion along this equivalence. The standard index consists of simple roots, so
`standardEisensteinFamily_isAutomorphicFunctionOn` applies at `λ = i x`.

The proof of `standardEisensteinFamily_isAutomorphicFunctionOn` starts with the same root
presentation and basis coordinates `e₀ : ℂᵐ ≃ Λ` as `exists_compactGrowthLift_standardEisensteinFamily`.
For each `j`, `eisensteinMeromorphicContinuation` supplies the continuation `Ev j` of
`E_P(v_j, ·)`.

1. Near each `t ∈ ℂᵐ` the continuation gives an open set `W_{j,t} ∋ t`, a uniform-growth space
   and a meromorphic map into it with domain of holomorphy `D_{j,t}`. Its function values are
   `Ev j (e₀ s)` and are automorphic forms for `s ∈ D_{j,t}`. Put
   `U_j = ⋃_t D_{j,t}`. Evaluating at an adelic point `g` (`comp_continuousLinearMap`) and
   gluing over the cover (`isMeromorphicOn_of_openCover`) shows that `s ↦ Ev j (e₀ s) g` is
   meromorphic on `ℂᵐ` with domain of holomorphy `U_j`. Thus `U_j` is open and dense, and
   `Ev j (e₀ s)` is automorphic for `s ∈ U_j`. The finite intersection `U₀ = ⋂_j U_j` is also
   open and dense.
2. The sum `∑_j b_j Ev j` is meromorphic with domain of holomorphy `U₀`. On a common regular
   chamber each `Ev j` equals the convergent Eisenstein series, so the sum agrees with `E`
   there. The identity theorem (`eqOn_of_eqOn_open`) gives
   `E(e₀ t) = ∑_j b_j(e₀ t) Ev j (e₀ t)` for `t ∈ O ∩ U₀`, where `O = e₀⁻¹(DE)`.
   Hence `E(e₀ t)` is automorphic there by closure of `automorphicFunctionsOn` under linear
   combinations.
3. Let `z = e₀⁻¹(λ) ∈ O`.
   `EisensteinJet.exists_weaklyHolomorphicGrowthLift_of_holomorphicCombination` gives an open
   `W ∋ z` in `O`, a uniform-growth space `𝔉^S_M` and a map `w : ℂᵐ → 𝔉^S_M` with
   underlying function `E(e₀ t)` on `W`. The map `t ↦ μ(w t)` is holomorphic on `W` for every
   continuous linear form `μ`.
4. The point `z` lies in the closure of the open set `O ∩ U₀`, and the function represented by
   `w(t)` is automorphic for `t ∈ W ∩ O ∩ U₀` by step 2.
   `isAutomorphicFunctionOn_of_weaklyHolomorphic_of_mem_closure` gives automorphy of the function
   represented by `w(z)`, which is `E(λ)`.

The lift lemma follows the normalization argument of
`EisensteinJet.exists_localGrowthLift_of_holomorphicCombination` and retains weak holomorphy.
Near `z`, `exists_common_normalization_of_meromorphic` gives a common scalar denominator `a`
and a weakly holomorphic numerator linear in the coefficient vector. Inserting the holomorphic
coefficients gives a weakly holomorphic numerator `num`. After evaluation at each adelic point,
the equality `num(t) = a(t) E(e₀ t)` holds on a dense subset of the neighbourhood and hence
throughout it by continuity. The germ of `a` at `z` is nonzero, so the removable-singularity
theorem `UniformGrowthFrechetSpace.exists_weaklyHolomorphic_of_mul_eq_eval` gives the lift.

The Taylor lemma applies the argument of `eisensteinHolomorphyAutomorphy` to a weakly holomorphic
map on an open set `V`. Choose a point `w₀` of the open automorphy set `S` close to `s₀ ∈ V`
and restrict to `t ↦ s₀ + t (w₀ − s₀)`. The disc `|t| < 2` maps into `V` and the preimage
of `S` in that disc is open and contains `t = 1`. The Taylor theorem
`isAdelicAutomorphicForm_taylorCoefficient` gives automorphy of the coefficients at `t = 0`.
By `apply_taylorCoefficient`, the constant coefficient evaluates to the value at `s₀`.
`isAutomorphicFunctionOn_evaluate_iff` gives the required automorphy predicate for that value.
