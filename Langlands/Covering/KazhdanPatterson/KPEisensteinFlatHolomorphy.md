# Holomorphy of the Kazhdan–Patterson Eisenstein series of a flat family in the range of convergence

Module `Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy`. The two general
holomorphy criteria are in the namespace `Langlands.Analysis.SeveralComplex`. The bounds for
Iwasawa weights and flat families are in `Langlands.Covering.GenuineAutomorphic`. The results on the
Kazhdan–Patterson cover are in `Langlands.KazhdanPatterson`.

Let `f ∈ 𝓕₀(ω)` be a section with real exponent `l`, and let `F` be the flat family through `f`.
On the open set `kpEisensteinConvergenceSet l` of parameters `ν ∈ ℂʳ` for which `l + Re ν` is
dominant, the module proves that the following functions are complex differentiable, that is,
holomorphic in the `r` complex variables `ν`:

- the Eisenstein series `ν ↦ E(g, F ν) = ∑_{γ ∈ B(K) \ GL_r(K)} F ν (σ(γ) g)`;
- the intertwining integrals `ν ↦ I_w (F ν) (g) = ∫_{N_w(𝔸)} F ν (w⁻¹ n g) dn`.

## Setting

The variables of the section `General` of `KPEisensteinSeries.lean`: cocycle data `D` for the tame
level with coefficient group `A`, the parameter `c`, the topologies of the local covers, `hOpen`,
`hπ`, `hA`, and the rational lift `σ` with `hσ`. The topology on the cover is `D.adelicTopology`,
and `μ` is a measure on `𝔸_K` with the Borel σ-algebra. In the results below, `ω` is a
quasicharacter of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`, `l` is its
real exponent (`IsKPEisensteinExponent D c ω l`), `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`,
and `F` is a flat family through `f` (`IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F`). No
dominance of `l` itself is assumed.

## Definition

- `borelBoxVertex ν₀ δ x` (namespace `Langlands.Covering.GenuineAutomorphic`), for `ν₀ ∈ ℂʳ`,
  `δ ∈ ℝ` and `x : Fin r → Bool`: the vector with coordinate `ν₀ i + δ` where `x i` is true and
  `ν₀ i - δ` where it is false. These are the `2ʳ` vertices of the box of half-width `δ` around
  `ν₀` in the real directions.

## Results

General several-variable criteria (namespace `Langlands.Analysis.SeveralComplex`; `ℂᵐ` is
`Fin m → ℂ` with the sup norm):

- `differentiableOn_tsum_of_locally_summable_bound`: let `f i : ℂᵐ → ℂ` be entire functions indexed
  by any type. Assume that every point `s₀ ∈ W` has a ball `ball s₀ ε` and a summable `u` with
  `‖f i s‖ ≤ u i` for `s` in that ball. Then `s ↦ ∑' i, f i s` is complex differentiable on `W`.
- `differentiableOn_integral_of_locally_integrable_bound`: let `f s x` be entire in `s ∈ ℂᵐ` for
  every `x` in a measure space. Assume that every point `s₀ ∈ W` has a ball `ball s₀ ε` and an
  integrable `b` such that, for `s` in that ball, `f s` is almost everywhere strongly measurable and
  `‖f s x‖ ≤ b x`. Then `s ↦ ∫ x, f s x ∂μ` is complex differentiable on `W`.

Bounds on boxes (namespace `Langlands.Covering.GenuineAutomorphic`):

- `iwasawaWeight_le_sum_vertices`: if `|sᵢ - aᵢ| ≤ δ` for all `i`, then
  `iwasawaWeight K r s g ≤ ∑_{x : Fin r → Bool} iwasawaWeight K r (a ± δ) g`. Here the vertex
  `a ± δ` has coordinate `aᵢ + δ` where `x i` is true and `aᵢ - δ` where it is false.
- `re_borelBoxVertex`: the real part of coordinate `i` of `borelBoxVertex ν₀ δ x` is
  `Re ν₀ᵢ + δ` or `Re ν₀ᵢ - δ`, according to `x i`.
- `dist_borelBoxVertex_le`: for `δ ≥ 0`, `dist (borelBoxVertex ν₀ δ x) ν₀ ≤ δ`.
- `norm_flatBorelFamily_le_sum_vertices`: if `|Re νᵢ - Re ν₀ᵢ| ≤ δ` for all `i`, then
  `‖flatBorelFamily p f ν e‖ ≤ ∑_{x : Fin r → Bool} ‖flatBorelFamily p f (borelBoxVertex ν₀ δ x) e‖`.
- `abs_re_sub_le_of_mem_ball`: if `ν` lies in the ball of radius `δ` around `ν₀` in `ℂʳ`, then
  `|Re νᵢ - Re ν₀ᵢ| ≤ δ` for every `i`.

On the Kazhdan–Patterson cover (namespace `Langlands.KazhdanPatterson`), under the assumptions of
the setting:

- `hasSummableBorelMajorants_flatBorelFamily`: for `ν ∈ kpEisensteinConvergenceSet l`, the function
  `flatBorelFamily (kpNumberFieldAdelicProjection D) f ν` satisfies `HasSummableBorelMajorants σ`.
  That is, the terms `F ν (σ(γ) e)` of its Eisenstein series have summable majorants that are
  uniform for `e` in a compact set.
- `differentiableOn_kpEisensteinSeries_flatBorelFamily`: for every `g` in the cover, the function
  `ν ↦ kpEisensteinSeries D σ (F ν) g` is complex differentiable on `kpEisensteinConvergenceSet l`.
- `differentiableOn_borelIntertwiningIntegral_flatBorelFamily`: assume moreover that `A` is finite
  and that `μ` is a Haar measure of covolume one (`IsCovolumeOneAdeleHaar μ`). Then for every
  permutation `w` and every `g`, the function `ν ↦ borelIntertwiningIntegral U μ w (F ν) g` is
  complex differentiable on `kpEisensteinConvergenceSet l`. Here `U` is
  `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`.

## Proofs

**Series.** Let `ε` be the radius of the ball around `s₀` and `r = ε / 4`. For `s ∈ ball s₀ r`, the
closed ball of radius `r` around `s` lies in `ball s₀ ε`. There `‖f i‖ ≤ u i`, so the Cauchy
estimate `norm_fderiv_le` of `ParametricIntegral.lean` gives `‖fderiv (f i) s‖ ≤ u i / r`. The
series converges at `s₀`, by comparison with `u`. Mathlib's `hasFDerivAt_tsum_of_isPreconnected`,
applied on the convex ball `ball s₀ r`, then gives a derivative of the sum at `s₀`.

**Integrals.** The radii are as for series. The Cauchy estimate gives
`‖fderiv (f · x) s‖ ≤ b x / r` on `ball s₀ r`, which is integrable. The derivative is measurable by
`aestronglyMeasurable_fderiv` of `ParametricIntegral.lean`. Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le` then gives a derivative of the integral at `s₀`.

**Bounds on boxes.** Write `yᵢ > 0` for the Iwasawa norms of `g`. For each `i`,
`yᵢ ^ sᵢ ≤ yᵢ ^ (aᵢ + δ) + yᵢ ^ (aᵢ - δ)`: the first term dominates when `yᵢ ≥ 1` and the second
when `yᵢ ≤ 1`, by monotonicity of `t ↦ yᵢ ^ t`. Take the product over `i` and expand it with
`Fintype.prod_sum`. The result is the sum over `x : Fin r → Bool` of the vertex weights. For flat
families, `‖F ν e‖ = iwasawaWeight (Re ν) (p e) · ‖f e‖`, by
`flatBorelFamily_eq_borelIwasawaHeightCharacter` (`GenuineBorelIwasawaHeight.lean`) and
`norm_borelIwasawaHeightCharacter` (`KPEisensteinFlatBorelExpansion.lean`). The real parts of the vertices `borelBoxVertex ν₀ δ x` are those of the vertices of the real box
(`re_borelBoxVertex`).

**Summable majorants.** `kpEisensteinSection_exists_norm_le_iwasawaWeight` gives the spherical bound
of `f` with exponent `l`. `HasKPEisensteinSphericalBound.flatBorelFamily` shifts it to `l + Re ν`,
which is dominant. `exists_kpEisensteinSummableMajorant_of_sphericalBound` then gives the
majorants.

**Holomorphy on the Kazhdan–Patterson cover.** A flat family through `f` equals
`flatBorelFamily (kpNumberFieldAdelicProjection D) f` (`IsFlatBorelFamily.eq_flatBorelFamily`), and
its value at a fixed point is entire in `ν` (`IsFlatBorelFamily.differentiable`). Let
`ν₀ ∈ kpEisensteinConvergenceSet l`. Since the set is open, it contains a ball of some radius `ε`
around `ν₀`. Put `δ = ε / 2`. The `2ʳ` vertices `borelBoxVertex ν₀ δ x` are at distance at most `δ` from `ν₀`
(`dist_borelBoxVertex_le`), so they lie in the set. On `ball ν₀ δ`, `F ν` is bounded pointwise by
the sum of the vertex members (`abs_re_sub_le_of_mem_ball`, `norm_flatBorelFamily_le_sum_vertices`).

- For the Eisenstein series, take for each vertex its summable majorant on the compact set `{g}`.
  Their sum bounds the terms `F ν (σ(γ) g)` uniformly for `ν ∈ ball ν₀ δ`, and the criterion for
  series applies.
- For the intertwining integrals, the integrand at `Y` is `F ν` evaluated at
  `σ(P_w)⁻¹ ñ(Y) g`. By `kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`, the integrand of
  each vertex member is integrable, and so is the integrand of `F ν` for `ν ∈ ball ν₀ δ`, which
  gives its measurability. The sum of the norms of the vertex integrands is an integrable bound on
  `ball ν₀ δ`, and the criterion for integrals applies.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, printed p. 109, state
that the Eisenstein series `E(g, ω, f₀)` converges absolutely when `σ(ω) - ρ` lies in the dominant
Weyl chamber. They add that the convergence is locally uniform, and that for an open set `U` of such
`ω` and `f₀ ∈ 𝓕₀(U)` the map `E(·, ·, f₀)` on `U` is analytic. The members of the flat family are
the sections `f₀` along the analytic family `ω|·|^ν` of quasicharacters (printed p. 108), and their
exponent is `l + Re ν`. The theorem `differentiableOn_kpEisensteinSeries_flatBorelFamily` is the
analyticity statement for these families, pointwise in `g`. For the intertwining integrals
`I_w f₀`, which enter the constant term of Proposition II.1.2 (printed p. 110), the source does not
state the analogue explicitly. The module proves it by the same argument of locally uniform
domination.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
