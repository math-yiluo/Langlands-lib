# Common convergence of the twisted integrals of truncated automorphic forms

Module `Langlands.Global.AdelicTwistedPairingConvergence`.

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §5.2,
p.320) defines the `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` of two automorphic forms
`φ, ψ ∈ 𝒜_P` as the sum over the standard parabolic subgroups `Q ⊆ P` of the integrals over
`Q(F) \ G(𝔸)¹` of

`Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x)) · e^{⟨ω, H_Q(x)⟩} · τ_Q^P(H_0(x) − T) · τ̂_P(H_0(x) − T)`

(`ArthurTruncation.twistedPairingIntegrand`). Lapid states that the integrals converge when `Re ω`
is sufficiently negative, with a reference to Jacquet–Lapid–Rogawski, *Periods of automorphic
forms* (1999), and gives no proof. This module proves the convergence in the form of the
proposition `TwistedTruncatedInnerProductCommonConvergenceStatement` of the module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductConvergenceStatement`:

* `ArthurTruncation.twistedTruncatedInnerProductCommonConvergence_of_rapidDecay`:
  `RelativeTruncationRapidDecayStatement → TwistedTruncatedInnerProductCommonConvergenceStatement`.

The hypothesis is the rapid decay of relatively truncated forms on Siegel sets (Arthur 2005,
Proposition 13.2(a), for the Levi subgroups), a proposition of the module
`Langlands.Global.AdelicRelativeTruncationRapidDecayStatement`; this module does not prove it. The
proof is the estimate of the integrand in the coordinates of a Siegel set of `Q(F) \ G(𝔸)¹`. It is
not taken from Jacquet–Lapid–Rogawski, which was not consulted.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
  §5.2, printed p.320, the integral `I(φ, ψ, T, ω)` and the statement that it converges if
  `Re(ω + E_P(φ) + E_P(ψ)) ⊆ 𝔞_{P,−}^*` for all `P`, and the integrals `I_P(φ, ψ, χ_C, T, ω)`,
  sums over `Q ⊆ P`; from printed p.318 on, `T` is sufficiently regular.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic analysis, the trace formula, and
  Shimura varieties*, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12): §13,
  Proposition 13.2(a), printed p.71, the rapid decay of `Λ^T φ` on Siegel sets; the partial
  truncation `Λ^{T,P_1}`, printed p.73.
- J. Arthur, *A trace formula for reductive groups I*, Duke Math. J. 45 (1978), 911–952,
  registered as `arthur-1978-trace-formula-reductive-groups-I`: §6, printed p.941, the Siegel sets
  `𝔖^{P_1}(T_0, ω)` covering `P_1(F) \ G(𝔸)`, in whose coordinates the integrand is estimated.

Throughout, `𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, `Q` is the standard parabolic subgroup
with `Δ_0^Q = SQ`, `M_Q` its Levi subgroup, `A_Q^G` the positive split component
(`relativePositiveSubgroup`), and `y_α(b)`, `α ∈ Δ_0 ∖ Δ_0^Q`, are the coroot coordinates of
`b ∈ A_Q^G` (`relativeSplitCoordinatesEquiv`), so that `H_Q(b) = ∑_α y_α(b) (α^∨)_Q`.

## Independence of the reflection data

The truncation operators are defined with arbitrary reflection data `D`, the family `𝓕` with its own
reflection data `𝓕.coroots`. The following lemmas (namespace `GroupScheme.ArthurRelative`) identify
the two.

* `realCoroot_eq_of_reflectionData`, `realCorootsOf_eq_of_reflectionData`: the real coroots do not
  depend on the reflection data; both satisfy the characterization `RelativeRootReflectionData.realCoroot_unique`
  for a Weyl-invariant inner product.
* `levelProjection_eq_of_reflectionData`: for `J ⊆ Δ_0` the projection `H ↦ H_P` (`Δ_0^P = J`) does
  not depend on the reflection data. It is the projection onto `𝔞_P` along the span of the coroots of
  `J`, and both subspaces are the same for `D` and `D'`.
* `weight_eq_of_reflectionData`: for `β ∈ J ⊆ Δ_0` the weight `ϖ_β` of `J` does not depend on the
  reflection data: it vanishes on `𝔞_P` and is determined on the coroots of `J`.
* `norm_tau_le`, `norm_tauHat_le`: `|τ_{P_1}^{P_2}(H)| ≤ 1` and `|τ̂_{P_1}^{P_2}(H)| ≤ 1`.

## Two facts on standard parabolic families

* `StandardParabolicFamily.weightCoordinate_eq_weight`: the weight coordinates
  `weightCoordinate J v α` of a family are the weights `ϖ_α(v)` of `G` (for `Δ_0`).
* `StandardParabolicFamily.abs_characterLog_le_siegelRootLogSize`: for a point `x` of the positive
  Siegel torus of `M_J` and `β ∈ Δ_0^J`, `|log |β(x)|| ≤ σ(x)`, where
  `σ(x) = 1 + ∑_{β ∈ Δ_0^J} |log |β(x)||` (`siegelRootLogSize`).

## Estimates on a Siegel chart

The chart points are `u · b · b_M(x) y · κ` with `u ∈ U_Q(𝔸)`, `b ∈ A_Q^G`, `x` a point of the positive
Siegel torus of `M_Q` (embedded by `b_M`), `y ∈ M_Q(𝔸)` and `κ ∈ K`. The lemmas are in the namespace
`ArthurTruncation`.

* `isIwasawaCompact_familyBot`, `mem_finsetIndex_iff`, `finsetIndex_val_eq`,
  `levelProjection_eq_family`: for `SQ ⊆ Δ_0`, the index `𝓕.finsetIndex SQ` has underlying set `SQ`,
  `K` is an Iwasawa compact subgroup for the minimal parabolic of `𝓕`, and the projection
  `levelProjection … D SQ` of the truncation operators is the projection of `𝓕`.
* `norm_twistedPairingIntegrand_le`: the integrand is bounded in absolute value by
  `|Λ^{T,Q}φ(g)| |Λ^{T,Q}ψ(g)| e^{Re ⟨ω, H_Q(g)⟩}`, because `|τ_Q^P|, |τ̂_P| ≤ 1`.
* `chart_product_le`: the arithmetic of the bound on a chart. From
  `A ≤ B_φ e^{r_φ (Y + σ)} e^{−nΛ}`, `B ≤ B_ψ e^{r_ψ (Y + σ)}`, `X ≤ S + E` and
  `e^{(r_φ + r_ψ)σ − nΛ} ≤ C' δ s` it follows that
  `A B e^X ≤ B_φ B_ψ C' e^E e^{S + (r_φ + r_ψ) Y} δ s`.
* `height_chart`, `map_height_chart`:
  `H_0(u b b_M(x) y κ) = H_Q(b) + H_0(b_M(x)) + H_0(y)`, from
  `StandardParabolicFamily.minimalHeight_chart` and `minimalHeight_positiveMap_mul` of the module
  `Langlands.Global.AdelicParabolicChartTorus`; the second lemma is the image of this identity under
  a linear map.
* `exists_norm_relativeTruncation_chart_le`. Let `φ'` be continuous and left invariant under
  `U_Q(𝔸) M_Q(F)`, and suppose that `Λ^{T,Q}φ'` satisfies the conclusion of
  `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (module
  `Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay`): for every compact `Ω ⊆ G(𝔸)`,
  every `τ` and every finite set `S` of characters spanning `X(T) ⊗ ℚ` there is `r ≥ 0` such that for
  every `n` there is `B` with `|Λ^{T,Q}φ'(a c)| ≤ B e^{rR} e^{−n ∑_{β ∈ SQ} β(H_0(a))}` for `a ∈ A_0`
  with `|χ(H_0(a))| ≤ R` (`χ ∈ S`) and `β(H_0(a)) ≥ τ` (`β ∈ SQ`) and `c ∈ Ω`. Then for a chamber
  threshold `t` and a compact `Ω_M ⊆ M_Q(𝔸)` there is `r ≥ 0` such that for every `n` there is
  `B ≥ 0` with

  `|Λ^{T,Q}φ'(u b b_M(x) y κ)| ≤ B e^{r (∑_α |y_α(b)| + σ(x))} e^{−n ∑_{β ∈ SQ} log |β(x)|}`

  for `x` in the chamber `{|β(x)| ≥ t, β ∈ Δ_0^Q}` and `y ∈ Ω_M`. Proof: `Λ^{T,Q}φ'` is left
  invariant under `U_Q(𝔸)` (`relativeTruncation_familyRadical_mul`), so `u` is removed;
  `b · b_M(x)` is a positive torus point `a` with `H_0(a) = H_Q(b) + H_0(b_M(x))`
  (`exists_chartTorusPoint`); `y κ` lies in the compact set `Ω_M · K`; for `β ∈ SQ`,
  `β(H_0(a)) = log |β(x)| ≥ log t` because `β` vanishes on `𝔞_Q`; and for a character `χ` of a
  finite generating set of the character lattice, `|χ(H_Q(b))| ≤ C_1 ∑_α |y_α(b)|` and
  `|χ(H_0(b_M(x)))| ≤ C_2 σ(x)` (`exists_abs_relativeSplitVector_le`,
  `exists_abs_le_of_mem_corootSubspace`), which gives the bound `R`.
* `exists_chart_cutoff`. For a compact `Ω_M` there are constants `c_α` such that at every chart
  point `g` with `y ∈ Ω_M`, `τ_Q^P(H_0(g) − T) ≠ 0` and `τ̂_P(H_0(g) − T) ≠ 0` imply
  `y_α(b) > c_α` for all `α`. Indeed the weights `ϖ_α`, `α ∈ Δ_0 ∖ SQ`, are positive on `H_0(g) − T`
  (`ArthurRelative.weight_pos_of_tau_tauHat`), `ϖ_α(H_Q(b)) = y_α(b)`, `ϖ_α` vanishes on
  `H_0(b_M(x))`, which lies in the span of the coroots of `SQ`, and `ϖ_α(H_0(y))` is bounded on
  `Ω_M`; so `c_α = ϖ_α(T) − sup_{Ω_M} |ϖ_α(H_0(y))|`.
* `exists_chart_exponent`. For `ω` and a compact `Ω_M` there is `E` with
  `Re ⟨ω, H_Q(g)⟩ ≤ ∑_α y_α(b) Re ⟨ω, (α^∨)_Q⟩ + E` at the chart points with `y ∈ Ω_M`:
  the projection to `𝔞_Q` fixes `H_Q(b) = ∑_α y_α(b) (α^∨)_Q`, kills `H_0(b_M(x))`, and
  `Re ⟨ω, H_Q(y)⟩` is bounded on `Ω_M`.
* `exists_enorm_twistedPairingIntegrand_chart_le`. If `Λ^{T,Q}φ` and `Λ^{T,Q}ψ` satisfy the chart
  bounds above (threshold `t`, compact `Ω_M`), then for every power `d` there are `c_α`, `r ≥ 0`
  and `B ≥ 0` such that for every `ω` there is `E` with

  `|integrand(u b b_M(x) y κ)| ≤ 1_{y(b) > c} · B e^E e^{∑_α (Re ⟨ω, (α^∨)_Q⟩ y_α(b) + r |y_α(b)|)} · δ(x) · σ(x)^{−d}`

  on the chart (`x` in the chamber, `y ∈ Ω_M`, `κ ∈ K`), where `δ` is the modulus of the Siegel
  torus of `M_Q` (`siegelModulusNN`). Off the support of the cut-off the integrand is `0`; on it,
  `exists_chart_cutoff` gives `y(b) > c`, and the bound is `chart_product_le` applied to the chart
  bound of `Λ^{T,Q}φ` for a large `n`, the chart bound of `Λ^{T,Q}ψ` for `n = 0`,
  `exists_chart_exponent`, and `StandardParabolicFamily.exists_leviChamber_exp_le`, which chooses
  `n` so that `e^{(r_φ + r_ψ) σ(x) − n ∑_{β ∈ SQ} log |β(x)|} ≤ C' δ(x) σ(x)^{−d}` on the chamber.
* `re_projectedSimpleCoroot_lt`: if `C ≥ 0` and `Re ⟨ω, β^∨⟩ < −C` for all `β ∈ Δ_0`
  (`ω ∈ negativeCorootParameters ν D C`), then `Re ⟨ω, (α^∨)_Q⟩ < −C` for every `α ∈ Δ_0 ∖ SQ`
  (`ArthurRelative.re_apply_levelProjection_realCoroot_le` of the module
  `Langlands.Global.AdelicTwistedPairingCone`).

## Convergence

* `exists_integrable_twistedPairingIntegrand_of_automorphicOn`. Let `SQ ⊆ SP ⊆ Δ_0`, let `φ`, `ψ`
  be automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` and let `T` be such that every automorphic form on
  `Q(F) U_Q(𝔸) \ G(𝔸)` has the rapid decay above (hypothesis `hLG`). Then there is `C ≥ 0` such
  that for every `ω ∈ negativeCorootParameters ν D C` the integrand of the `Q`-term is integrable
  on `Q(F) \ G(𝔸)¹` for the quotient measure of any Haar measure `μ₁` of `G(𝔸)¹`. The steps:

  1. `hLG` applies to `φ`, `ψ`, and `exists_norm_relativeTruncation_chart_le` bounds `Λ^{T,Q}φ`,
     `Λ^{T,Q}ψ` on the charts.
  2. `StandardParabolicFamily.exists_parabolicQuotient_lintegral_le` (module
     `Langlands.Global.AdelicParabolicQuotientSiegelBound`) supplies a threshold `t`, a compact
     `Ω_M`, a power `d`, a finite constant `L` and a Haar measure `da` on `A_Q^G` such that every
     measurable `f ≥ 0` on `G(𝔸)`, left invariant under `Q(F)`, with
     `f(u b b_M(x) y κ) ≤ Φ(b) δ(x) σ(x)^{−d}` on the charts has
     `∫_{Q(F) \ G(𝔸)¹} f ≤ L ∫ δ_Q(b)^{−1} Φ(b) da`.
  3. The absolute value `f` of the integrand is measurable and left invariant under `Q(F)`
     (`measurable_twistedPairingIntegrand`, `twistedPairingIntegrand_rationalParabolic_mul`), and
     `exists_enorm_twistedPairingIntegrand_chart_le` gives the chart bound with
     `Φ(b) = 1_{y(b) > c} · B e^E e^{∑_α (Re ⟨ω, (α^∨)_Q⟩ y_α(b) + r |y_α(b)|)}`.
  4. With `d_α` the exponents of the density `δ_Q^{−1}` in the coordinates `y`
     (`relativeSplitDensityCoefficient`), take `C = r + ∑_α |d_α|`. For
     `ω ∈ negativeCorootParameters ν D C`, `re_projectedSimpleCoroot_lt` gives
     `Re ⟨ω, (α^∨)_Q⟩ + r + |d_α| < 0` for every `α`, and
     `StandardParabolicFamily.lintegral_relativePositive_lt_top` (module
     `Langlands.Global.AdelicTwistedPairingSplitIntegral`) shows `∫ δ_Q(b)^{−1} Φ(b) da < ∞`: an
     integral over the orthant `{y_α > c_α}` of an exponential that decays in every coordinate.
  5. `integrable_parabolicNormOneQuotientMeasure` passes from the quotient of the canonical Haar
     measure to the quotient measure of `μ₁`, and `parabolicNormOneSubgroup_eq_familyParabolic`
     identifies the subgroup `Q(F) ∩ G(𝔸)¹` used by `twistedTruncatedInnerProduct` with that of the
     family.

* `twistedPairingIntegrand_familyConstantTerm`: for continuous `φ`, `ψ` on
  `U_P(𝔸) M_P(F) \ G(𝔸)` the integrand of the `Q`-term for `φ`, `ψ` is the integrand for the
  constant terms `φ_Q`, `ψ_Q`, because `Λ^{T,Q}φ_Q = Λ^{T,Q}φ`
  (`relativeTruncation_familyConstantTerm`).

* `exists_integrable_twistedPairingIntegrand`: the same convergence for automorphic forms `φ`, `ψ`
  on `P(F) U_P(𝔸) \ G(𝔸)`. The constant terms `φ_Q`, `ψ_Q` are automorphic on
  `Q(F) U_Q(𝔸) \ G(𝔸)` (Library theorem `constantTermAutomorphy`), the previous theorem applies to
  them, and `twistedPairingIntegrand_familyConstantTerm` identifies the integrands.

* `twistedTruncatedInnerProductCommonConvergence_of_rapidDecay`. The threshold `c₀` is the one of
  `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`, which derives the hypothesis `hLG`
  for every `SQ` and every `T` with `c₀ < α(T)` (`α ∈ Δ_0`) from
  `RelativeTruncationRapidDecayStatement`. Given `SP`, such a `T` and finite families `φ_a`, `ψ_b`,
  the previous theorem gives a constant `C(SQ, a, b) ≥ 0` for each of the finitely many triples
  `(SQ ⊆ SP, a, b)`. Let `C_max` bound them and take
  `W = negativeCorootParameters ν D (max C_max 0)`. Its preimage under every complex linear
  isomorphism `ℂ^n ≃ 𝔞_{0,ℂ}^*` is open and it is nonempty
  (`isOpen_preimage_negativeCorootParameters`, `negativeCorootParameters_nonempty`), and it is
  contained in `negativeCorootParameters ν D (C(SQ, a, b))` for every triple, so that for `ω ∈ W`
  all the integrals defining `I_P(φ_a, ψ_b, τ̂_P, T, ω)` converge absolutely.
