# Vanishing of the rank-two local Jacquet integrals

Module `Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerLocalVanishing`.

## Mathematical content

This module proves the support part of Theorem II.3.1 a) of D. A. Kazhdan and S. J. Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), pp. 130–131, for the convergent finite Whittaker
expression `kpRankTwoFiniteWhittakerCoefficient` of the rank-two example (§II.3, p. 130). The
setting is that of the statement `KPRankTwoWhittakerResidueStatement`: the `n`-fold cover of
`GL_2` over a number field `K`, a nonzero ideal `𝔄` with support `S`, the levels `L`
(`KPRankTwoWhittakerLevels`), the additive character `ψ` of `𝔸_K`
(`IsKPRankTwoGaussAdditiveCharacter`), the self-dual Haar measures `μ_v`
(`IsKPRankTwoSelfDualHaar`) and the lifted upper root parametrizations `u_v` with the Kubota
level condition `IsKPRankTwoKubotaLevel`.

For a finite place `v`, the local Jacquet integral
`kpRankTwoWhittakerLocalJacquetIntegral` of a section `f₀` at the translate `h` is
`∫ ψ_v(-x) f₀(η w₀ u_v(x) h) dμ_v(x)`. The main results are:

- `exists_kpRankTwoWhittakerLocalJacquetIntegral_eq_zero_at`: for each finite place `v` there is
  `c > 0`, with `c = 1` when `v ∉ S`, such that the local Jacquet integral of every section right
  invariant under `KPRankTwoWhittakerLevels.localLevel D L v` vanishes at every `h` whose
  projection is diagonal, `diag(a, b)`, with `|a / b|_v > c` (`kpRankTwoLocalRootAbs`).
- `exists_kpRankTwoWhittakerLocalJacquetIntegral_eq_zero`: the same with one function
  `c' : FinitePlace K → ℝ`, stated for the covered adelic torus `kpAdelicTorusPreimage`: if
  `D.coverMap x = h` and `c' v < kpRankTwoFiniteRootNorm D h v`, the local Jacquet integral at `v`
  translated by the component `x_v` vanishes.
- `kpRankTwoFiniteWhittakerCoefficient_eq_zero_of_eq_zero`: the finite Whittaker coefficient is
  `0` when the local factors at one finite place vanish for every rational torus element `γ`.

Together, when `c' v < |a/b|_v` at some finite place `v`, the finite Whittaker expression of the
source vanishes for every section of the test family. This is the support condition
`(∃ v, c' v < rootNorm h v) → ρ h = 0` of `HasKPRankTwoWhittakerResidueProperties`.

In the source, the bound comes from the theory of the exceptional representations. Here it is
proved directly from right invariance under the level, which is elementary. The constant at
`v ∈ S` is `max(|x₀|_v / |α|_v, |x₀|_v)`, where `α` is a nonzero element of `𝔄` and `x₀` is any
element with `ψ_v(x₀) ≠ 1`. This constant may be larger than the one in the source, which the
statement allows.

## Auxiliary results

- `kpRankTwoWhittakerLocalJacquetIntegral_eq_zero_of_shift`: if the integrand's section values
  are invariant under `x ↦ x + s` and `ψ(s) ≠ 1`, the integral is `0`. Translation invariance of
  the Haar measure (`integral_add_right_eq_self`) gives `I = ψ(-s) I`.
- `multiplicativeHom_eq_of_map_eq`: two homomorphisms from the additive group of a field in
  which `N` is invertible agree if they agree after a map whose kernel is central and killed by
  `N`. Each `x` is an `N`-th power `y^N`, and `pow_eq_of_map_eq_of_central_kernel` applies.
- `upperUnipotent_two_entry_mem`: an upper unipotent `2 × 2` matrix has all entries in a subring
  once its corner entry is.
- `conj_eq_of_projection_diagonal`: if `h` projects to `diag(a, b)`, then
  `h u(t) h⁻¹ = u(t a / b)`. The two homomorphisms `t ↦ h u(t) h⁻¹` and `t ↦ u(t a / b)` have
  the same projection by a `2 × 2` matrix computation. They agree by
  `multiplicativeHom_eq_of_map_eq` with `N = n`, because the kernel of the projection of a local
  cover is central and consists of `n`-th roots of unity.
- `mem_kpNumberFieldIntegralRings_inl_iff_norm_le_one`: an element of `K_v` lies in `𝒪_v` exactly
  when its image in `v.adicCompletion K` has norm at most one.
- `kpAdeleSingle_inl_eq_finiteAdditiveInclusion`: the adele supported at `v` with component `x`
  is the finite additive inclusion of the image of `x` in `v.adicCompletion K`.
- `exists_ne_one_of_isKPRankTwoSelfDualHaar`: a character with a self-dual Haar measure is
  nontrivial. If `ψ_v = 1`, the annihilator of `𝒪_v` is all of `K_v`, which has infinite Haar
  measure because `K_v` is not compact. This contradicts the self-duality condition, which says
  that `μ(𝒪_v)` times the measure of the annihilator is `1`.
- `mem_kpLocalLiftedUnipotent_of_mem_kpRankTwoWhittakerLocalUnipotent`: the local unipotent
  lifts of the rank-two example lie in the canonical upper-unipotent lift
  `kpLocalLiftedUnipotent`.
- `projection_apply_ne_of_coverMap_mem_kpAdelicTorusPreimage`: the local components of a family
  of local covers over the covered adelic torus have diagonal projections.
- `kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs`: `kpRankTwoFiniteRootNorm D h v` equals
  the local root absolute value of the component at `v` of any family of local covers over `h`.

## Proof of the local vanishing

Fix `v`, a section `f₀` right invariant under the level `K_v` at `v`, and `h` with projection
`diag(a, b)`, `r = a / b`. If `u_v(t) ∈ K_v`, then by `conj_eq_of_projection_diagonal`
`u_v(x + t r) h = u_v(x) h u_v(t)`, and right invariance gives `f₀(η w u_v(x + t r) h) =
f₀(η w u_v(x) h)`. By `kpRankTwoWhittakerLocalJacquetIntegral_eq_zero_of_shift`, the integral
vanishes as soon as `ψ_v(t r) ≠ 1` for some such `t`.

- If `v ∈ S`, choose `x₀` with `ψ_v(x₀) ≠ 1` and a nonzero `α ∈ 𝔄`, and put `t = x₀ / r`. When
  `|r|_v > max(|x₀|_v / |α|_v, |x₀|_v)`, both `t` and `t / α` lie in `𝒪_v`. So `t ∈ α 𝒪_v` lies in
  the ideal `L.idealAt v` (hypothesis `hL`), and `u_v(t)` lies in the level by the Kubota level
  condition `hK`. Also `ψ_v(t r) = ψ_v(x₀) ≠ 1`.
- If `v ∉ S` and `|r|_v > 1`, then `r ∉ 𝒪_v`. The conductor condition in
  `IsKPRankTwoGaussAdditiveCharacter` (`ψ_v` is trivial on `r 𝒪_v` only when `r ∈ 𝒪_v`) gives
  `y ∈ 𝒪_v` with `ψ_v(r y) ≠ 1`. Put `t = y`. The level at `v` is the lifted tame level
  (`L.tameAway`). The element `u_v(y)` lies in the canonical upper-unipotent lift, and its
  projection has entries in `𝒪_v` by `upperUnipotent_two_entry_mem`, so it lies in the level.

The global theorem chooses the constants place by place. It rewrites the finite root norm by
`kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs` and obtains the diagonal projection from
`projection_apply_ne_of_coverMap_mem_kpAdelicTorusPreimage`. For the finite Whittaker
coefficient, every term of the sum over `(Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ` has a
vanishing infinite product (`tprod_of_exists_eq_zero`), so the sum is `0`.
