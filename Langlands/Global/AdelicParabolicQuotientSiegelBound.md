# Integrals over a rational parabolic quotient on a Siegel chart of the Levi

Let `G` be a connected reductive group over a number field `F`, given with a standard parabolic
family, let `P = M U` be the standard parabolic subgroup of an index `J`, with Levi `M`, unipotent
radical `U` and positive split factor `A_P^G` (the group `relativePositiveSubgroup`), and let `K`
be an Iwasawa compact subgroup of `G(𝔸)`. The module bounds integrals over
`P(F) ∩ G(𝔸)¹ \ G(𝔸)¹` of nonnegative measurable functions that are left invariant under
`P(F)`. Such bounds give convergence of the terms of truncation expansions taken over a
parabolic quotient. All results are stated for an arbitrary standard index `J`, including the
whole group.

## The radical-compact average

`radicalCompactIntegral f y` is

`∫_K ∫_{fd(U(F) \ U(𝔸))} f(n y k) dn dk`,

where `dk` is the Haar probability measure of `K` and `dn` is the Haar measure of `U(𝔸)` that
gives the chosen Borel fundamental domain of `U(F)` mass one
(`AdelicSubgroupPoints.normalizedHaarMeasure`).

- `setLIntegral_normalizedHaar_eq_lowerConstantTerm`: for any closed subgroup functor `U` and
  measurable `f ≥ 0` with `f(q x g) = f(x g)` for rational `q`, the integral of `v ↦ f(v g)` over
  the fundamental domain for Haar measure scaled by the inverse quotient mass is the constant
  term `ConstantTermAverage.lowerConstantTerm F G U f g`.
- `isProbabilityMeasure_restrict_fundamentalDomain`: `dn` restricted to the fundamental domain is
  a probability measure (compactness of `U(F) \ U(𝔸)`).
- `measurable_radicalCompactIntegral`: the average is measurable in `y` when `f` is.
- `radicalCompactIntegral_le`: if `f` is left `P(F)`-invariant, every coset `U(F) n` meets a set
  `Ω_N ⊆ U(𝔸)`, and `f(n y k) ≤ c` for `n ∈ Ω_N` and `k ∈ K`, then the average at `y` is at most
  `c`. Each point of the fundamental domain is moved into `Ω_N` by an element of `U(F) ⊆ P(F)`,
  which leaves `f` unchanged, and the measures have mass one.
- `radicalCompactIntegral_rational_mul`: for left `P(F)`-invariant `f` and `q ∈ M(F)`, the average
  at `q y` equals the average at `y`. By the first item the inner integral is the constant term
  of `f` along `U`, and the constant term is left invariant under `P(F)`
  (`ConstantTermAverage.lowerConstantTerm_mul_left`, which uses that `P(F)` normalizes `U(F)` and
  `U(𝔸)`).

## Relative Iwasawa coordinates

`exists_lintegral_parabolicQuotient_eq` gives a Haar measure `da` on `A_P^G` (σ-finite) such
that for every measurable left `P(F)`-invariant `f ≥ 0`

`∫_{P(F) \ G(𝔸)¹} f = ∫_{A_P^G} δ_P(b)⁻¹ ∫_{fd(M(F) \ M(𝔸)¹)} radicalCompactIntegral f (b m) dm db`.

Here the quotient carries the Haar quotient measure, `δ_P(b)⁻¹` is `relativePositiveDensity`,
`dm` is the Haar measure of `M(𝔸)¹` on the chosen fundamental domain of `M(F) ∩ M(𝔸)¹`, and `b`
and `m` are mapped to `G(𝔸)` through `positivePointMap` and the Levi embedding.

The proof starts from the last clause of `relativeCorootIwasawaMeasure`. That clause states
that the map `(n, b, m, k) ↦ P(F) n b m k` sends the product of `dn` on the fundamental domain of
`U(F)`, `δ_P(b)⁻¹ da`, the Haar measure on the fundamental domain of `M(F)` and `dk` to the
quotient measure. Left `P(F)`-invariance makes `q ↦ f(q.out)` measurable
(`LeftCosetSpace.measurable_out_of_invariant`). It also identifies its value at `P(F) g` with
`f(g)` (`LeftCosetSpace.out_mk_of_invariant`). The product integral is then rearranged by
Tonelli's theorem (`lintegral_prod`, `lintegral_prod_symm'`, `lintegral_lintegral_swap`). The
density is removed by `lintegral_withDensity_eq_lintegral_mul`. All factor measures are finite
except `da`, which is σ-finite.

## The Siegel bound

`exists_parabolicQuotient_lintegral_le` assumes that `(T₁, k)` completes the torus of `M` to an
algebraic Siegel setup of `M` (`AdelicSiegelFactors.IsSiegelAlgebraicSetup`). It produces a
compact `Ω_N ⊆ U(𝔸)`, a chamber threshold `t`, a compact `Ω_M ⊆ M(𝔸)`, an exponent `d`, a finite
constant `L` and a σ-finite Haar measure `da` on `A_P^G`, none depending on the function. For
every measurable left `P(F)`-invariant `f ≥ 0` on `G(𝔸)` and every `Φ : A_P^G → [0, ∞]`, suppose

`f(n · b · a y · k) ≤ Φ(b) δ_{M}(a) σ_M(a)⁻ᵈ`

whenever `n ∈ Ω_N`, `b ∈ A_P^G`, `a` lies in the weak simple-root chamber of `M` with threshold
`t`, `y ∈ Ω_M` and `k ∈ K`. Here `a` is mapped to `M(𝔸)` by `positiveMap`, `δ_M(a)` is
`siegelModulusNN` and `σ_M(a)` is `siegelRootLogSize`, one plus the sum of the absolute
simple-root logarithms of `a`. Then

`∫_{P(F) \ G(𝔸)¹} f ≤ L ∫_{A_P^G} δ_P(b)⁻¹ Φ(b) db`.

Proof. `Ω_N` is a compact set meeting every coset of `U(F)` in `U(𝔸)`
(`AdelicSubgroupPoints.exists_isCompact_rational_mul_mem_range`). `exists_normOneSiegelIntegralBound`
for `M` supplies compact chart factors (`ω_N`, `ω_M`, a compact subgroup `K_M`), the threshold
`t`, a finite set `W`, the exponent `d` and the constant `L`. A compact set `S` contains all
conjugates `a⁻¹ n a` with `n ∈ ω_N` and `a` in the chamber
(`exists_isCompact_conj_unipotent_of_generic`). Put `Ω_M = S · ω_M · K_M · W`. Fix `b` and let
`F_b(m)` be the radical-compact average of `f` at `b m`. It is measurable and left
`M(F)`-invariant, because `b` is central in `M` (`positivePointMap_commute`) and by
`radicalCompactIntegral_rational_mul`. A chart point `n m a k w` of `M` equals `a y` with
`y = (a⁻¹ n a) m k w ∈ Ω_M`, because `a` commutes with the minimal Levi
(`IsSiegelAlgebraicSetup.commute_torus_minimalLevi`). So `radicalCompactIntegral_le` and the
hypothesis bound `F_b` on the chart by `Φ(b) δ_M(a) σ_M(a)⁻ᵈ`. The integral of `F_b` over the
fundamental domain of `M(F)` equals its integral over `M(F) \ M(𝔸)¹`
(`LeftCosetSpace.lintegral_discreteQuotientMeasure`), and that integral is at most `Φ(b) L` by
`exists_normOneSiegelIntegralBound`. Integrating over `b` with
`exists_lintegral_parabolicQuotient_eq` gives the bound.

## Origin

The statements are derived lemmas, not results quoted from the literature. They combine two
standard tools: integration in the relative Iwasawa decomposition `G(𝔸)¹ = U(𝔸) A_P^G M(𝔸)¹ K`,
and the finiteness of Siegel-set integrals of `M(F) \ M(𝔸)¹` against `δ_M(a)` times a negative
power of the root logarithms. Sets of the shape `ω 𝔖_M A_P K`, with `ω` compact in `U(𝔸)` and
`𝔖_M` a Siegel set of `M(𝔸)¹`, are the sets of representatives for `P(F) \ G(𝔸)` used in the
proof of Lemma 5.1 of J. Arthur, *A trace formula for reductive groups I: terms associated to
classes in G(Q)*, Duke Math. J. 45 (1978), 911–952, printed p. 936.
