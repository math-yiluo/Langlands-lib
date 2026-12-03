# Integrability of the unfolded Levi pairing of a `Γ'` term, from rapid decay

Module `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction`.

Let `R ⊆ Q` be standard parabolic subgroups of a connected reductive group `G` over a number field
`F` (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `φ`, `ψ ∈ 𝒜_Q` automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)`,
`g ∈ G(𝔸)`, `X ∈ 𝔞_0` and `T` a truncation parameter beyond a threshold. To unfold the `R`-term
of the relatively truncated pairing, one needs the function

`m ↦ Λ^{T,R} φ(ι(m) g) · Γ'^Q_R(H_0(ι(m) g) − T, X) · conj(ψ(ι(m) g))`

to be integrable on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`, where `ι : M_Q → G` is the Levi embedding.
The estimate adapts the trace-kernel substitution and Levi regrouping of Arthur 1981,
*The trace formula in invariant form*, §2, pp. 16–17, to the form pairing of Lapid 2011,
*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, formula (11), p. 321.
The shift uses the unnumbered inversion
identity on p. 13, which defines the function computed by the alternating sum in (2.1).
The integrability claim is `RelativeTruncationGammaTermIntegrableStatement` of the module
`Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableStatement`. This module proves

* `ArthurTruncation.relativeTruncationGammaTermIntegrable_of_rapidDecay`:
  `RelativeTruncationRapidDecayStatement → RelativeTruncationGammaTermIntegrableStatement`.

The proof uses the root-logarithm estimate of `RelativeTruncationRapidDecayStatement` for
`Λ^{T,R} φ` on Siegel sets of `M_R`. Its underlying rapid-decrease property is Arthur 2005,
*An introduction to the trace formula*, pp. 70–71, Proposition 13.2(a). For fixed `X`, the factor
`Γ'^Q_R` confines the relative split coordinate to a bounded set (Arthur 1981, Lemma 2.1,
p. 14). The proof combines this support bound, relative rapid decay and moderate growth of
`ψ` in the coordinates of a Siegel set of `M_Q` adapted to `R ∩ M_Q`.

Throughout, `𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, `𝓕_Q` is the standard parabolic family
`𝓕.intrinsicStandardFamily` of the Levi subgroup `M_Q`, and `R ∩ M_Q` is its parabolic subgroup with
index `𝓕.intrinsicStandardIndex`, with Levi subgroup `M_R` and unipotent radical `U_{R,Q}`. The
positive split component of `R ∩ M_Q` is `A_R^Q` (`relativePositiveSubgroup`), and `y_α(b)`,
`α ∈ SQ ∖ SR`, are the coroot coordinates of `b ∈ A_R^Q` (`relativeSplitCoordinatesEquiv`), so that
`H_R(b) = ∑_α y_α(b) (α^∨)_R` (`relativeSplitVector`). For a point `x` of the positive Siegel torus
of `M_R`, `δ(x)` is the modulus `siegelModulusNN` and `σ(x) = 1 + ∑_{β ∈ SR} |log |β(x)||` is
`siegelRootLogSize`.

## Auxiliary facts

* `eq_of_forall_eval_eq`: two real cocharacters of a split torus with the same values on all
  characters are equal, by the perfect pairing `isPerfPair_of_isSplitTorus`.
* `StandardParabolicFamily.exists_sum_abs_le_of_relativeSplitVector`: for a standard parabolic
  family and an index `J` there is `C ≥ 0` such that `∑_α |y_α| ≤ C M` whenever `|β(v)| ≤ M` for all
  simple roots `β ∉ Δ_0^J`, where `v = ∑_α y_α (α^∨)_J`. Indeed `y_α` is the weight `ϖ_α(v)`
  (`relativeSplitVector_weight`), every weight is a combination of simple roots with nonnegative
  coefficients (`ArthurRelative.exists_weight_eq_sum_eval`), and the roots of `Δ_0^J` vanish on `v`.
* A private lemma: `|log |β(x)|| ≤ σ(x)` for a simple root `β` of the Levi subgroup.
* `StandardParabolicFamily.exists_chart_eq_torus`: for `n ∈ U_{R,Q}(𝔸)`, `b ∈ A_R^Q`, a positive
  point `x` of the Siegel torus of `M_R` (embedded by `b_M`), `y ∈ M_R(𝔸)`, `κ ∈ M_Q(𝔸)` and
  `g ∈ G(𝔸)`,

  `ι(n · b · b_M(x) y · κ) g = ι(n) · a · ι(y κ) g`

  with `a` a positive point of the maximal split torus whose height in `M_Q` is
  `H_R(b) + H_0(b_M(x))`. This is `StandardParabolicFamily.exists_chartTorusPoint` (module
  `Langlands.Global.AdelicParabolicChartTorus`) for the family `𝓕_Q`, mapped to `G`.
* `ArthurTruncation.height_positiveTorusMap_eq_intrinsic`: the height `H_0` of a positive torus
  point of `G` equals the height in `M_Q` of the same torus point. Both are computed by
  `eval_height_torus`.
* `ArthurTruncation.abs_gammaPrime_le_one`: `|Γ'^P_R(H, X)| ≤ 1`, by the product formula
  `ArthurRelative.gammaPrime_eq_prod`, each factor being a difference of two indicators.

## The bound on a Siegel chart

`ArthurTruncation.exists_gammaTerm_chart_bound`. Let `f` be a function on `G(𝔸)` that is left
invariant under `U_R(𝔸)` and satisfies the conclusion of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (module
`Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay`): for every compact `Ω ⊆ G(𝔸)`, every
`τ` and every finite set `S` of characters spanning `X(T) ⊗ ℚ` there is `r ≥ 0` such that for every
`n` there is `B` with `|f(a c)| ≤ B e^{rR} e^{−n ∑_{β ∈ SR} β(H_0(a))}` for `c ∈ Ω` and positive
torus points `a` with `|χ(H_0(a))| ≤ R` (`χ ∈ S`) and `β(H_0(a)) ≥ τ` (`β ∈ SR`). Let `ψ` satisfy
`|ψ(x)| ≤ C_ψ ‖x‖^{r_0}`. Then for compact sets `Ω_N ⊆ U_{R,Q}(𝔸)` and `Ω_M ⊆ M_R(𝔸)`, a chamber
threshold `t`, an Iwasawa compact subgroup `K'` of `M_Q(𝔸)` and a power `d` there are `R_b` and
`E ≥ 0` such that at the chart points `z = ι(n · b · b_M(x) y · κ) g`,

`|f(z) Γ'^Q_R(H_0(z) − T, X) conj ψ(z)| ≤ [∑_α |y_α(b)| ≤ R_b] · E · δ(x) · σ(x)^{−d}`

for `n ∈ Ω_N`, `b ∈ A_R^Q`, `x` in the chamber `{|β(x)| ≥ t, β ∈ SR}`, `y ∈ Ω_M` and `κ ∈ K'`.

The constants. Let `S` be the union of `Δ_0` and a finite set of characters such that `S` spans
`X(T) ⊗ ℚ` (`exists_finite_ambient_characters_span`). Let `Ω` be the compact set of the points
`ι(y κ) g`, `y ∈ Ω_M`, `κ ∈ K'`, and `Ω_1` the image of `Ω_N` in `G(𝔸)`. The hypothesis on `f` for
`Ω`, `τ = log t` and `S` gives `r`; the moderate growth of `ψ` gives `B_ψ`, `r_ψ ≥ 0` with
`|ψ(c_1 a c)| ≤ B_ψ e^{r_ψ R}` for `c_1 ∈ Ω_1`, `c ∈ Ω`
(`exists_norm_mul_positiveTorusMap_mul_le_of_moderateGrowth`). Arthur's support bound
`ArthurRelative.exists_abs_eval_le_of_gammaPrime_ne_zero` gives `C_Γ` such that
`Γ'^Q_R(H, X) ≠ 0` implies `|α(H_R)| ≤ C_Γ M_X` for `α ∈ SQ ∖ SR`, where
`M_X = ∑_{β ∈ SQ ∖ SR} |ϖ_β^Q(X)|` and `H_R` is the projection `levelProjection` of `H` to `𝔞_R`.
The continuous function `c ↦ ∑_{α ∈ SQ ∖ SR} |α((H_0(c) − T)_R)|` is bounded on `Ω` by some `M_c`.
With `C_y` the constant of `exists_sum_abs_le_of_relativeSplitVector` for `𝓕_Q`, put
`M_0 = C_Γ M_X + max(M_c, 0)` and `R_b = C_y M_0`. For each `χ ∈ S` there are constants `C_1(χ)`,
`C_2(χ)` with `|χ(H_R(b))| ≤ C_1(χ) ∑_α |y_α(b)|` and `|χ(v)| ≤ C_2(χ) ρ` for `v` in the span of
the coroots of `SR` with `|β(v)| ≤ ρ` for `β ∈ SR` (`exists_abs_relativeSplitVector_le`,
`exists_abs_le_of_mem_corootSubspace`); let `D_1`, `D_2` be their sums over `S`.
`StandardParabolicFamily.exists_leviChamber_exp_le` gives `n` and `C_n` with
`e^{(r + r_ψ) D_2 σ(x) − n ∑_{β ∈ SR} log |β(x)|} ≤ C_n δ(x) σ(x)^{−d}` on the chamber. With the
constant `B` of the hypothesis on `f` for this `n`, `E = |B| B_ψ e^{(r + r_ψ) D_1 R_b} C_n`.

The estimate at a chart point `z`. By `exists_chart_eq_torus`, `z = u a c` with `u ∈ U_R(𝔸)` the
image of `n` (`map_intrinsicRadical_mem`), `c = ι(y κ) g ∈ Ω` and `a` a positive torus point with
`H_0(a) = v_b + v_x`, where `v_b = H_R(b)` and `v_x = H_0(b_M(x))`
(`height_positiveTorusMap_eq_intrinsic`). Hence `H_0(z) = v_b + v_x + H_0(c)`
(`height_familyRadical_mul`, `height_positiveTorusMap_mul`). The vector `v_x` lies in the span of the
coroots of `SR` and `β(v_x) = log |β(x)|` (`minimalHeight_positiveMap_mem`,
`eval_minimalHeight_positiveMap`); the roots of `SR` vanish on `v_b`. The projection to `𝔞_R` fixes
`v_b` and kills `v_x`; here the projection of the family `𝓕_Q` is identified with that of `G` by
`nestedProjectedCoroots`. So `(H_0(z) − T)_R = v_b + (H_0(c) − T)_R`.

If `Γ'^Q_R(H_0(z) − T, X) = 0` there is nothing to prove. Otherwise the support bound gives, for every
`β ∈ SQ ∖ SR`, `|β(v_b)| ≤ C_Γ M_X + M_c ≤ M_0`, hence `∑_α |y_α(b)| ≤ R_b`. Then for `χ ∈ S`,
`|χ(H_0(a))| ≤ C_1(χ) R_b + C_2(χ) σ(x) ≤ R_x := D_1 R_b + D_2 σ(x)`, and for `β ∈ SR`,
`β(H_0(a)) = log |β(x)| ≥ log t`. Therefore

* `|f(z)| = |f(a c)| ≤ |B| e^{r R_x} e^{−n ∑_{β ∈ SR} log |β(x)|}`,
* `|Γ'^Q_R(H_0(z) − T, X)| ≤ 1`,
* `|ψ(z)| ≤ B_ψ e^{r_ψ R_x}`,

and the product is at most
`|B| B_ψ e^{(r + r_ψ) D_1 R_b} e^{(r + r_ψ) D_2 σ(x) − n ∑_{β ∈ SR} log |β(x)|} ≤ E δ(x) σ(x)^{−d}`.

## Integrability

`ArthurTruncation.integrable_gammaTerm_of_torusTranslateDecay`. Let `SR ⊆ SQ ⊆ Δ_0`, `φ`, `ψ ∈ 𝒜_Q`,
`μ_M` a Haar measure on `M_Q(𝔸)¹`, and let `T` be such that every `φ' ∈ 𝒜_R` has the decay
`|Λ^{T,R} φ'(a c)| ≤ B e^{rR} e^{−n ∑_{β ∈ SR} β(H_0(a))}` above (hypothesis `hLG`). Then for all
`g` and `X` the function `m ↦ Λ^{T,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T, X) conj(ψ(ι(m) g))` is
integrable on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` for the quotient measure of `μ_M`. The steps:

1. `M_Q(𝔸)` has an Iwasawa compact subgroup `K'` for the minimal parabolic subgroup of `𝓕_Q`
   (Library theorem `AdelicGroupPoints.parabolicIwasawaStatement`), and `M_R` has an algebraic Siegel
   setup (`exists_leviSiegelAlgebraicSetup`). For the family `𝓕_Q` and its parabolic `R ∩ M_Q`,
   `StandardParabolicFamily.exists_parabolicQuotient_lintegral_le` (module
   `Langlands.Global.AdelicParabolicQuotientSiegelBound`) supplies compact sets `Ω_N`, `Ω_M`, a
   threshold `t`, a power `d`, a finite constant `L` and a Haar measure `da` on `A_R^Q` such that
   every measurable `f ≥ 0` on `M_Q(𝔸)`, left invariant under `(R ∩ M_Q)(F)`, with
   `f(n b b_M(x) y κ) ≤ Φ(b) δ(x) σ(x)^{−d}` on the charts has
   `∫_{(R ∩ M_Q)(F) \ M_Q(𝔸)¹} f ≤ L ∫ δ_R(b)^{−1} Φ(b) da`.
2. The constant term `φ_R` is in `𝒜_R` (Library theorem `constantTermAutomorphy`) and
   `Λ^{T,R} φ_R = Λ^{T,R} φ` (`relativeTruncation_familyConstantTerm`), so `hLG` gives the decay of
   `Λ^{T,R} φ`. Moreover `Λ^{T,R} φ` is left invariant under `U_R(𝔸)`
   (`relativeTruncation_familyRadical_mul`), and `ψ` has moderate growth as an automorphic form.
   Hence `exists_gammaTerm_chart_bound` applies and gives `R_b` and `E`.
3. The integrand `f_M(m) = Λ^{T,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T, X) conj(ψ(ι(m) g))` on
   `M_Q(𝔸)` is measurable (`measurable_relativeTruncation`, `measurable_gammaPrime_height`) and left
   invariant under `(R ∩ M_Q)(F)`: the image under `ι` of a rational point of `R ∩ M_Q` is a
   rational point of `R` and of `Q` (`map_intrinsicParabolic_mem_rationalImage`,
   `map_levi_mem_rationalImage`), the product `Λ^{T,R} φ · Γ'^Q_R` is left invariant under `R(F)`
   (`relativeTruncation_mul_gammaPrime_rationalParabolic_mul`) and `ψ` under `Q(F)`.
4. Step 1 applies to `|f_M|` with `Φ(b) = [∑_α |y_α(b)| ≤ R_b] · E`. With `d_α` the exponents of
   the density `δ_R^{−1}` in the coordinates `y` (`relativeSplitDensityCoefficient`) and
   `d'_α = |d_α| + 1`, the function `Φ` vanishes unless `y_α(b) > −R_b − 1` for all `α` and is at
   most `E e^{∑_α d'_α R_b} e^{−∑_α d'_α y_α(b)}` there, because `y_α(b) ≤ R_b` on the support. So
   `StandardParabolicFamily.lintegral_relativePositive_lt_top` (module
   `Langlands.Global.AdelicTwistedPairingSplitIntegral`), with exponents `s_α = −d'_α` and
   `s_α + |d_α| = −1 < 0`, shows `∫ δ_R(b)^{−1} Φ(b) da < ∞`. Hence the integral of `|f_M|` over the
   quotient, for the quotient of the canonical Haar measure, is finite.
5. `μ_M` is a positive multiple of the canonical Haar measure, and the quotient measure is
   homogeneous in the measure on the group (a private lemma). The function on the quotient is
   measurable by `Langlands.Global.measurable_comp_out`. This gives the integrability.

`ArthurTruncation.relativeTruncationGammaTermIntegrable_of_rapidDecay`. The threshold `c₀` is the one
of `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`, which derives the hypothesis `hLG`
for every `SR` and every `T` with `c₀ < α(T)` for all `α ∈ Δ_0` from
`RelativeTruncationRapidDecayStatement`. The previous theorem then gives the integrability for all
`SR ⊆ SQ`, Haar measures `μ_M`, forms `φ`, `ψ ∈ 𝒜_Q`, `g` and `X`.
