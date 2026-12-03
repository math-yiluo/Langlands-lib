# Common convergence of the twisted Levi integrals of truncated automorphic forms

Module `Langlands.Global.AdelicLeviTwistedPairingConvergence`.

Lapid gives the convergence criterion for the norm-one twisted integral in *On Arthur's
asymptotic inner product formula of truncated Eisenstein series* (2011), §5.2, printed p.320.
In §7, printed p.324, he uses the integral on the norm-one Levi and averages the right
translates over `K`. The weighted adelic version `leviTwistedTruncatedInnerProduct`, defined
in `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, sums over the standard
parabolic subgroups `R ⊆ Q` the integrals over `K × (R ∩ M_Q)(F) \ M_Q(𝔸)` of

`β(y(m)) · m^{−(x + x̄')} · Λ^{T,R}φ(m k) · conj(Λ^{T,R}ψ(m k)) · e^{⟨ω, H_R(m) − H_Q(m)⟩} · τ_R^Q(H_0(m) − T)`

(`leviTwistedPairingIntegrand`), where `β` is a continuous compactly supported weight in the
coordinates `y(m)` of `H_Q(m) ∈ 𝔞_Q`. For the regularization, Lapid credits Jacquet–Lapid–Rogawski,
*Periods of automorphic forms* (1999), §12, printed pp.207–208, where equation (48) uses a
`K`-averaged Levi pairing. This module proves common convergence for the weighted integral in the form of
`LeviTwistedTruncatedInnerProductCommonConvergenceStatement` of the module
`Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductConvergenceStatement`:

* `ArthurTruncation.leviTwistedTruncatedInnerProductCommonConvergence_of_rapidDecay`:
  `RelativeTruncationRapidDecayStatement → LeviTwistedTruncatedInnerProductCommonConvergenceStatement`.

The hypothesis is the rapid decay of relatively truncated forms on Siegel sets, the Levi analogue
of Arthur 2005, Proposition 13.2(a), printed p.71. The proof follows the ambient estimate in
`Langlands.Global.AdelicTwistedPairingConvergence`. It uses the decomposition
`M_Q(𝔸) = A_Q × M_Q(𝔸)¹` and Siegel charts adapted to `R ∩ M_Q` on `M_Q(𝔸)¹`. The compact
support of `β` controls the split direction `A_Q`, and compactness of `K` gives estimates
uniform in the right translates `m k`.

Throughout, `𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, `R ⊆ Q` are the standard parabolic
subgroups with `Δ_0^R = SR ⊆ SQ = Δ_0^Q`, `M_Q` is the Levi component of `Q`, and `A_Q` the split
component of `M_Q`, with positive points `b` (`positivePointMap`).

## Sets with disjoint translates and fundamental domains

* `LeftCosetSpace.setLIntegral_le_setLIntegral_fundamentalDomain`. Let `Γ` be a discrete subgroup
  of a second countable topological group `H` with a left invariant measure, `t` a measurable set
  no two distinct points of which are `Γ`-translates of each other, and `g ≥ 0` a left
  `Γ`-invariant function. Then `∫_t g ≤ ∫_𝔉 g` for the chosen fundamental domain `𝔉` of `Γ`
  (`LeftCosetSpace.fundamentalDomain`). Proof: `∫_t g` is the sum over `γ ∈ Γ` of the integrals of
  `g` over `γ t ∩ 𝔉`, and these sets are pairwise disjoint subsets of `𝔉`.

## Integration over a quotient of `M(𝔸) = A_M × M(𝔸)¹`

Here `M` is an affine group scheme of finite type over `F` with a central split torus `A` such that
the restriction of characters `X^*(M) → X^*(A)` is injective with image of finite index (namespace
`InducedInnerProductIntegrable`).

* `setLIntegral_fundamentalDomain_le_positive_normOne`. Let `Γ` be a discrete subgroup of `M(𝔸)`
  and `Γ'` a discrete subgroup of `M(𝔸)¹` contained in `Γ`. For a Haar measure `μ_M` and a
  measurable `H_f ≥ 0` on `M(𝔸)`, left invariant under `Γ'`, the integral of `H_f` over the chosen
  fundamental domain of `Γ` is at most a constant times
  `∫_{A_M} ∫_{𝔉'} H_f(b n) dn db`, with `𝔉'` the chosen fundamental domain of `Γ'` in `M(𝔸)¹`,
  `db` the measure `normalizedPositiveHaarMeasure` on the positive points of `A` and `dn` the Haar
  measure `Measure.haar` of `M(𝔸)¹`. The constant is the ratio of `μ_M` to the Haar measure
  `Measure.haar` of `M(𝔸)`. Proof: `Measure.haar` on `M(𝔸)` is the image of the product `db dn`
  (`map_normalizedPositiveHaarMeasure_prod`, module `Langlands.Global.AdelicSplitCenterHaar`); for a
  fixed `b`, the set of `n` with `b n` in the fundamental domain of `Γ` has no two distinct
  `Γ'`-translates, because `b` is central and `Γ' ⊆ Γ`, and the previous lemma applies.
* `integrable_prod_discreteQuotient_of_positive_normOne`. Let `κ` be a finite measure on a
  measurable space `X` and `W` a jointly measurable function on `X × M(𝔸)`, left `Γ`-invariant in
  the second variable. If `∫_{𝔉'} |W(x, b n)| dn ≤ B(b)` for all `x`, `b` and `∫ B(b) db < ∞`, then
  `(x, q) ↦ W(x, q.out)` is integrable on `X × Γ \ M(𝔸)` for the product of `κ` and the quotient
  of `μ_M`. Measurability on the quotient is
  `LeftCosetSpace.measurable_out_of_invariant_prod` (module
  `Langlands.Global.LeftCosetCompactFactorUnfolding`).

## Weighted kernels on `K × Γ \ M(𝔸)`

Here `p : P → G`, `l : M → P` and `a : A → M` are homomorphisms of group schemes with `M` connected
reductive, `a` a split component of `M`, and `l` admitting a retraction `π : P → M`; `e` is a linear
coordinate system on `X^*(P) ⊗ ℝ` and `y(b)` are the coordinates of `H_P(b)`
(`positiveCoordinates`).

* `isCompact_image_tsupport_positiveCoordinates_mul`: for a compactly supported `β` and a compact
  subgroup `K` of `G(𝔸)`, the products `b k` of the positive points `b` of `A` in the closed
  support of `b ↦ β(y(b))` with the points `k ∈ K` form a compact subset of `G(𝔸)`
  (`hasCompactSupport_positiveCoordinates`, module
  `Langlands.Global.AdelicInducedInnerProductIntegrable`).
* `integrable_weightedKernel`. Let `Γ` be a discrete subgroup of `M(F)`, `Γ'` a discrete subgroup
  of `M(𝔸)¹` contained in `Γ`, and `k(z, g)` a jointly measurable function of `z, g ∈ G(𝔸)` such
  that `m ↦ k(m, g)` is left `Γ`-invariant on `M(𝔸)` and `k(b m, g) = k(m, b g)` for the positive
  points `b` of `A`. If `∫_{𝔉'} |k(n, b κ)| dn ≤ C_fin < ∞` for all `κ ∈ K` and all `b` with
  `β(y(b)) ≠ 0`, then for a continuous compactly supported `β` and a parameter `λ` the function
  `(κ, m) ↦ β(y(m)) m^λ k(m, κ)` is integrable on `K × Γ \ M(𝔸)` for the product of the Haar
  probability of `K` and the quotient of a Haar measure of `M(𝔸)`. Proof: `β(y(m))` and `m^λ` are
  invariant under `M(F)` and under right multiplication by `M(𝔸)¹`, so that at `m = b n` the
  integrand is `β(y(b)) b^λ k(n, b κ)`; the previous theorem applies with
  `B(b) = |β(y(b)) b^λ| C_fin`, a continuous compactly supported function of `b` times a constant.

## Three facts on standard parabolic families

For a standard parabolic family `fam` and an index `J` (`Δ_0^P = J`), in the namespace
`StandardParabolicFamily`:

* `exists_lower_bound_of_relativeSplitVector`: there is `C ≥ 0` such that `y_α ≥ −C M` for all
  `α ∈ Δ_0 ∖ Δ_0^P` whenever `M ≥ 0` and `β(∑_α y_α (α^∨)_P) ≥ −M` for every simple root
  `β ∉ Δ_0^P`. Indeed `y_α` is the value of the weight `ϖ_α` on the vector, `ϖ_α` is a combination
  of simple roots with nonnegative coefficients (`ArthurRelative.exists_weight_eq_sum_eval`), and
  the simple roots in `Δ_0^P` vanish on the vector.
* `exists_torus_of_positivePointMap`: the image in `G(𝔸)` of a positive point `b` of the split
  component `A_P` is the image of a point `t` of the maximal split torus whose logarithm is the
  functional of a real cocharacter `v ∈ 𝔞_P` (from `exists_torus_of_positiveSplitComponent`, module
  `Langlands.Global.AdelicRelativeTruncationSplitOrbit`).
* `exists_leviRetraction`: the Levi component `M_P` is a retract of `P`.

## The estimate on Siegel charts of the Levi subgroup

The parabolic subgroup `R ∩ M_Q` of `M_Q` is the member of index
`𝓕.intrinsicStandardIndex Q R` of the standard parabolic family
`𝓕.intrinsicStandardFamily Q` of `M_Q`. Its chart points are `m = n · b · b_M(x) y · κ` with `n` in
the adelic points of its unipotent radical, `b` in its relative positive split component, with
coroot coordinates `y_α(b)` for the simple roots `α` of `M_Q` outside `M_R`
(`relativeSplitCoordinatesEquiv`), `x` a point of the positive Siegel torus of `M_R` (embedded by
`b_M`), `y ∈ M_R(𝔸)` and `κ` in a subgroup `K'` of `M_Q(𝔸)` that is Iwasawa compact for the minimal
parabolic subgroup of `M_Q`.

* `ArthurTruncation.exists_leviPairing_chart_bound`. Let `f₁`, `f₂` be functions on `G(𝔸)`, left
  invariant under the adelic points of the unipotent radical of `R`, each with the bound of
  `exists_norm_relativeTruncation_positiveTorusMap_mul_le` (module
  `Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay`): for every compact `Ω ⊆ G(𝔸)`,
  every `τ` and every finite set `S` of characters spanning `X(T) ⊗ ℚ` there is `r ≥ 0` such that
  for every `n` there is `B` with `|f(a c)| ≤ B e^{rR} e^{−n ∑_{β ∈ SR} β(H_0(a))}` for positive
  torus points `a` with `|χ(H_0(a))| ≤ R` (`χ ∈ S`) and `β(H_0(a)) ≥ τ` (`β ∈ SR`) and `c ∈ Ω`.
  Then for a compact `Ω_g ⊆ G(𝔸)`, a compact `Ω_M ⊆ M_R(𝔸)`, a chamber threshold `t` and a power
  `d` there are constants `c_α`, `r ≥ 0`, `B ≥ 0` such that for every `ω` there is `E` with

  `|f₁(m g)| |f₂(m g)| e^{Re ⟨ω, H_R(m) − H_Q(m)⟩} |τ_R^Q(H_0(m) − T)| ≤ 1_{y(b) > c} · B e^E e^{∑_α (s_α y_α(b) + r |y_α(b)|)} · δ(x) · σ(x)^{−d}`

  at the chart points `m` with `x` in the chamber `{|β(x)| ≥ t, β ∈ Δ_0^R}`, `y ∈ Ω_M`, `κ ∈ K'`,
  and for all `g ∈ Ω_g`. Here `s_α = Re ⟨ω, α̌_R − (α̌_R)_Q⟩` for the projection `α̌_R` of the coroot
  to `𝔞_R` (`projectedSimpleCoroot`), `δ` is the modulus of the Siegel torus of `M_R`
  (`siegelModulusNN`) and `σ(x) = 1 + ∑_β |log |β(x)||` (`siegelRootLogSize`). The steps:

  1. `StandardParabolicFamily.exists_chart_eq_torus` (module
     `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction`) writes the image of
     the chart point in `G(𝔸)` as `u · a · c₀` with `u` in the unipotent radical of `R`, `a` a
     positive point of the maximal split torus with `H_0(a) = v_b + v_x`,
     `v_b = ∑_α y_α(b) α̌_R`, `v_x = H_0(b_M(x))` in the span of the coroots of `Δ_0^R`, and
     `c₀` the image of `y κ`, which lies in a compact set `Ω_0`. So
     `m g = u · a · (c₀ g)` with `c₀ g ∈ Ω_0 Ω_g`, `u` is removed by the invariance, and
     `H_0(m) = v_b + v_x + H_0(c₀)`.
  2. The characters `χ` of a finite set spanning `X(T) ⊗ ℚ` satisfy
     `|χ(v_b)| ≤ C_1 ∑_α |y_α(b)|` and `|χ(v_x)| ≤ C_2 σ(x)`
     (`exists_abs_relativeSplitVector_le`, `exists_abs_le_of_mem_corootSubspace`, module
     `Langlands.Global.AdelicParabolicChartTorus`), and `β(H_0(a)) = log |β(x)| ≥ log t` for
     `β ∈ SR`. The hypotheses give
     `|f₁(m g)| ≤ B₁ e^{r₁ D (Y + σ(x))} e^{−n ∑_{β ∈ SR} log |β(x)|}` with `Y = ∑_α |y_α(b)|`
     and `D` the sum of the constants `C_1`, `C_2` of the characters of the spanning set, and
     the same for `f₂` with `n = 0`; `n` is chosen by
     `StandardParabolicFamily.exists_leviChamber_exp_le` so that
     `e^{(r₁ + r₂) D σ(x) − n ∑_β log |β(x)|} ≤ C' δ(x) σ(x)^{−d}` on the chamber.
  3. The cut-off. If `τ_R^Q(H_0(m) − T) ≠ 0`, then `β(H_R(m) − T_R) > 0` for every
     `β ∈ SQ ∖ SR` (`ArthurRelative.tau_eq`). Since `H_R(m) = v_b + H_R(c₀)` and
     `|β(H_R(c₀) − T_R)|` is bounded by a constant `M_0` on `Ω_0`, `β(v_b) ≥ −M_0`, and
     `exists_lower_bound_of_relativeSplitVector` for the family of `M_Q` gives
     `y_α(b) > c_α := −C M_0 − 1`. Where `τ_R^Q` vanishes the left side is `0`.
  4. The exponent. With `ω' = ω ∘ (1 − π_Q)`, where `π_Q` is the projection to `𝔞_Q`,
     `⟨ω, H_R(m) − H_Q(m)⟩ = ω'(H_R(m))` because `π_Q π_R = π_Q`
     (`levelProjection_nested`, module `Langlands.Global.AdelicNestedProjectedCoroots`), and
     `ω'(H_R(m)) = ∑_α y_α(b) ω'(α̌_R) + ω'(H_R(c₀))`; the real part of the last term is bounded
     by `E` on `Ω_0`.
  5. `chart_product_le` (module `Langlands.Global.AdelicTwistedPairingConvergence`) combines the
     three bounds, and `|τ_R^Q| ≤ 1`.

## The kernel of the Levi pairing

* `ArthurTruncation.leviPairingKernel hG hi D hK hρ SR SQ T ω φ ψ z g` is, for `z, g ∈ G(𝔸)`,

  `Λ^{T,R}φ(z g) · conj(Λ^{T,R}ψ(z g)) · e^{⟨ω, H_R(z) − H_Q(z)⟩} · τ_R^Q(H_0(z) − T)`.

  The integrand `leviTwistedPairingIntegrand` at `k ∈ K`, `m ∈ M_Q(𝔸)` is `β(y(m)) m^{−(x + x̄')}`
  times the kernel at `z = m`, `g = k`.
* `norm_leviPairingKernel`: the absolute value of the kernel is
  `|Λ^{T,R}φ(z g)| |Λ^{T,R}ψ(z g)| e^{Re ⟨ω, H_R(z) − H_Q(z)⟩} |τ_R^Q(H_0(z) − T)|`.
* `measurable_leviPairingKernel`: the kernel is jointly measurable in `(z, g)` for measurable `φ`,
  `ψ` left invariant under the rational points of the unipotent radicals of the standard parabolic
  subgroups contained in `R` (`measurable_relativeTruncation`, `measurable_tau_relative`).
* `leviPairingKernel_rational_mul`: for `φ`, `ψ` left invariant under `R(F)`, the kernel is left
  invariant under `R(F)` in `z`: `Λ^{T,R}` preserves the invariance
  (`relativeTruncation_rationalParabolic_mul`), `H_R` and `H_Q` are invariant under
  `R(F) ⊆ Q(F)`, and so is `τ_R^Q(H_0(·) − T)`.
* `leviPairingKernel_torus_mul`: if `t` is a point of the maximal split torus whose logarithm is
  the functional of some `v ∈ 𝔞_Q` and `z` commutes with `t`, then the kernel at `(t z, g)` is the
  kernel at `(z, t g)`: `H_0(t z) = H_0(t) + H_0(z)` with `H_0(t) ∈ 𝔞_Q ⊆ 𝔞_R`, so that
  `H_R − H_Q` and `τ_R^Q` do not see `t`.

## The Levi pairing in the coordinates `M_Q(𝔸) = A_Q × M_Q(𝔸)¹`

* `map_intrinsicParabolic_mem_rationalImage_standard`: the image in `G(𝔸)` of a rational point of
  the parabolic subgroup `R ∩ M_Q` of `M_Q` is a rational point of `R`.
* `leviPairingKernel_positivePointMap_mul`: for a positive point `b` of `A_Q`, `m ∈ M_Q(𝔸)` and
  `g ∈ G(𝔸)`, the kernel at `(b m, g)` is the kernel at `(m, b g)`
  (`exists_torus_of_positivePointMap`, `leviPairingKernel_torus_mul`; `b` is central in `M_Q`).
* `exists_lintegral_leviPairingKernel_le`. Let `φ`, `ψ ∈ 𝒜_Q`, let `T` be such that every
  automorphic form on `R(F) U_R(𝔸) \ G(𝔸)` has the decay of
  `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`), and let `Ω_g`
  be a compact subset of `G(𝔸)`. Then there is `C ≥ 0` such that for every
  `ω ∈ negativeCorootParameters ν D C` (that is, `Re ⟨ω, α^∨⟩ < −C` for all `α ∈ Δ_0`) the
  integrals of `|kernel(n, g)|` over `n` in the chosen fundamental domain of `(R ∩ M_Q)(F)` in
  `M_Q(𝔸)¹` are bounded by a finite constant, uniformly for `g ∈ Ω_g`. The steps:

  1. The constant terms `φ_R`, `ψ_R` are automorphic on `R(F) U_R(𝔸) \ G(𝔸)` (Library theorem
     `constantTermAutomorphy`), `Λ^{T,R}φ_R = Λ^{T,R}φ`
     (`relativeTruncation_familyConstantTerm`) and `Λ^{T,R}φ` is left invariant under `U_R(𝔸)`
     (`relativeTruncation_familyRadical_mul`). So `hLG` gives the hypotheses of
     `exists_leviPairing_chart_bound` for `f₁ = Λ^{T,R}φ`, `f₂ = Λ^{T,R}ψ`.
  2. `StandardParabolicFamily.exists_parabolicQuotient_lintegral_le` (module
     `Langlands.Global.AdelicParabolicQuotientSiegelBound`), for the family of `M_Q` and its
     parabolic subgroup `R ∩ M_Q`, with `K'` an Iwasawa compact subgroup of `M_Q(𝔸)` (Library
     theorem `AdelicGroupPoints.parabolicIwasawaStatement`), supplies a threshold `t`, a compact
     `Ω_M`, a power `d`, a finite constant `L` and a Haar measure `da` on the relative positive
     split component such that every measurable `f ≥ 0` on `M_Q(𝔸)`, left invariant under
     `(R ∩ M_Q)(F)`, with `f(n b b_M(x) y κ) ≤ Φ(b) δ(x) σ(x)^{−d}` on the charts, has
     `∫_{(R ∩ M_Q)(F) \ M_Q(𝔸)¹} f ≤ L ∫ δ_{R ∩ M_Q}(b)^{−1} Φ(b) da`.
  3. For `g ∈ Ω_g` the function `f(m) = |kernel(m, g)|` is measurable and left invariant under
     `(R ∩ M_Q)(F)`, and `exists_leviPairing_chart_bound` gives the chart bound with
     `Φ(b) = 1_{y(b) > c} · B e^E e^{∑_α (s_α y_α(b) + r |y_α(b)|)}`, which does not depend on `g`.
  4. With `d_α` the exponents of the density `δ_{R ∩ M_Q}^{−1}` in the coordinates `y`
     (`relativeSplitDensityCoefficient`), take `C = r + ∑_α |d_α|`. For a simple root `α` of
     `M_Q` outside `M_R`, the projected coroot of the family of `M_Q` is the projection `(α^∨)_R`
     of the coroot of `G` (`nestedProjectedCoroots`) and `(α^∨)_Q = 0`, so that
     `s_α = Re ⟨ω, (α^∨)_R⟩ < −C` for `ω ∈ negativeCorootParameters ν D C`
     (`ArthurRelative.re_apply_levelProjection_realCoroot_le`, module
     `Langlands.Global.AdelicTwistedPairingCone`). Hence `s_α + r + |d_α| < 0` and
     `StandardParabolicFamily.lintegral_relativePositive_lt_top` (module
     `Langlands.Global.AdelicTwistedPairingSplitIntegral`) shows
     `∫ δ_{R ∩ M_Q}(b)^{−1} Φ(b) da < ∞`.

* `exists_integrable_leviPairing_family`. With `φ`, `ψ`, `T` as above, let `Γ` be a discrete
  subgroup of `M_Q(F)` whose image in `G(𝔸)` lies in `R(F)` and which contains the rational points
  of `R ∩ M_Q`, `μ_M` a Haar measure of `M_Q(𝔸)`, `β` continuous with compact support and `λ` a
  parameter. Then there is `C ≥ 0` such that for every `ω ∈ negativeCorootParameters ν D C` the
  function `(k, m) ↦ β(y(m)) m^λ kernel(m, k)` is integrable on `K × Γ \ M_Q(𝔸)`. Proof:
  `integrable_weightedKernel` for the kernel `leviPairingKernel`, with `Γ' = (R ∩ M_Q)(F)` in
  `M_Q(𝔸)¹`; its hypotheses are `measurable_leviPairingKernel`, `leviPairingKernel_rational_mul`,
  `leviPairingKernel_positivePointMap_mul`, and the uniform bound of
  `exists_lintegral_leviPairingKernel_le` on the compact set of the products `b k`
  (`isCompact_image_tsupport_positiveCoordinates_mul`).

## Convergence

* `exists_integrable_leviPairing_of_eq`: the previous theorem for
  `Γ = leviParabolicRationalSubgroup i ν SR J` and the quotient measure
  `leviParabolicQuotientMeasure i ν SR J μ_M`, with the Levi component and the parabolic subgroup
  written as the standard ones `Standard.leviScheme i ν J`, `Standard.parabolicScheme i ν J` of a
  set `J` of characters equal to the index set of `Q` in `𝓕`. This is the form in which
  `leviTwistedPairingIntegrand` is written (`J = SQ`); the proof replaces `J` by the index set
  and checks the two inclusions between `Γ` and `(R ∩ M_Q)(F)`.
* `leviTwistedTruncatedInnerProductCommonConvergence_of_rapidDecay`. The threshold `c₀` is the one
  of `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`, which derives the hypothesis
  `hLG` for every `SR` and every `T` with `c₀ < α(T)` (`α ∈ Δ_0`) from
  `RelativeTruncationRapidDecayStatement`. Given `SQ`, such a `T` and finite families `φ_a`, `ψ_b`,
  the previous theorem with `λ = −(x + x̄')` gives a constant `C(SR, a, b) ≥ 0` for each of the
  finitely many triples `(SR ⊆ SQ, a, b)`. Let `C_max` bound them and take
  `W = negativeCorootParameters ν D (max C_max 0)`. Its preimage under every complex linear
  isomorphism `ℂ^n ≃ 𝔞_{0,ℂ}^*` is open and it is nonempty
  (`isOpen_preimage_negativeCorootParameters`, `negativeCorootParameters_nonempty`), and it is
  contained in `negativeCorootParameters ν D (C(SR, a, b))` for every triple, so that for `ω ∈ W`
  all the integrals defining `leviTwistedTruncatedInnerProduct` for `φ_a`, `ψ_b` converge
  absolutely (`IsLeviTwistedTruncatedInnerProductConvergent`).
