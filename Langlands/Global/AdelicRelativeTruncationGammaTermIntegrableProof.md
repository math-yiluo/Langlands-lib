# Integrability of the unfolded Levi integrands of the terms of Arthur's `Γ'` expansion

Module `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableProof`, namespace
`Langlands.Global`. It proves the proposition `RelativeTruncationGammaTermIntegrableStatement` of
the module `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableStatement` as the theorem

- `relativeTruncationGammaTermIntegrable : RelativeTruncationGammaTermIntegrableStatement`,

at exactly that type, with every hypothesis of the statement. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
[Statement](AdelicRelativeTruncationGammaTermIntegrableStatement.md)

## The result

Let `R ⊆ Q` be standard parabolic subgroups of `G` (simple roots `SR ⊆ SQ`), `ι : M_Q → G` the
Levi embedding, `φ`, `ψ` automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)`, `g ∈ G(𝔸)` and `X ∈ 𝔞_0`.
There is a threshold `c₀` such that for every truncation parameter `T₁` with `c₀ < α(T₁)` for all
simple roots `α`, every Haar measure on `M_Q(𝔸)¹` and all such data, the function

`m ↦ Λ^{T₁,R} φ(ι(m) g) · Γ'^Q_R(H_0(ι(m) g) − T₁, X) · conj(ψ(ι(m) g))`

is integrable on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` for the quotient measure. This justifies unfolding
the `R`-term of the relatively truncated pairing. The unfolding adapts the substitution and
Levi regrouping for Arthur's trace kernel (Arthur 1981, §2, pp. 16–17).

## Imports

- `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction`, for the implication
  `ArthurTruncation.relativeTruncationGammaTermIntegrable_of_rapidDecay :
  RelativeTruncationRapidDecayStatement → RelativeTruncationGammaTermIntegrableStatement`;
- `Langlands.Global.AdelicRelativeTruncationRapidDecayProof`, for the theorem
  `relativeTruncationRapidDecay : RelativeTruncationRapidDecayStatement`: relatively truncated
  automorphic forms `Λ^{T,R} φ` are rapidly decreasing on Siegel sets of the Levi quotients
  beyond a threshold. The root-logarithm estimate is the one in that statement. Its underlying
  rapid-decrease property is Arthur 2005, pp. 70–71, Proposition 13.2(a).

## Proof

The theorem is the term

`ArthurTruncation.relativeTruncationGammaTermIntegrable_of_rapidDecay relativeTruncationRapidDecay`.

The implication is proved in the module
`Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction` (see its Markdown page). Its
argument, in outline:

1. From the rapid decay statement, the theorem
   `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (module
   `Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay`) obtains a threshold `c₀` and, for
   every `T₁` beyond it, a decay estimate for `Λ^{T₁,R} φ'` (`φ'` automorphic on the level of
   `R`) at the points `a c`, with `a` a positive point of the maximal split torus and `c` in a
   compact set: a fixed exponential growth in `|χ(H_0(a))|` times `e^{−n ∑_{β ∈ SR} β(H_0(a))}`
   for every `n`. The threshold of the theorem is this `c₀`.
2. On a Siegel chart of `M_Q` adapted to `R ∩ M_Q`, the point `ι(n · b · x · y · κ) g` is written as
   `u · a · c` with `u ∈ U_R(𝔸)`, `a` a positive torus point and `c` in a compact set
   (`StandardParabolicFamily.exists_chartTorusPoint`, module
   `Langlands.Global.AdelicParabolicChartTorus`). The factor `Γ'^Q_R(· , X)` vanishes unless the
   coordinates of `b` in `𝔞_R^Q` lie in a bounded set (Arthur 1981, Lemma 2.1, p.14), `|Γ'| ≤ 1`,
   `ψ` has moderate growth and `Λ^{T₁,R} φ = Λ^{T₁,R} φ_R` decays as in step 1. The result is a
   bound of the integrand on the chart by an indicator of a bounded set of `b` times the modulus
   of `x` times a negative power of the size of `x` (`ArthurTruncation.exists_gammaTerm_chart_bound`).
3. The integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` of a nonnegative left invariant function with such a
   chart bound is at most a constant times an integral over the split component `A_R^Q`
   (`StandardParabolicFamily.exists_parabolicQuotient_lintegral_le`, module
   `Langlands.Global.AdelicParabolicQuotientSiegelBound`, applied to the standard parabolic family
   of `M_Q`: integration in the relative Iwasawa decomposition and the finiteness of Siegel-set
   integrals on the Levi of `R ∩ M_Q`). The remaining integral over `A_R^Q` is finite by
   `StandardParabolicFamily.lintegral_relativePositive_lt_top` (module
   `Langlands.Global.AdelicTwistedPairingSplitIntegral`).
4. A general Haar measure on `M_Q(𝔸)¹` is a positive multiple of the canonical one, and the
   quotient measure scales accordingly; measurability of the integrand on the quotient comes from
   its left invariance under `(R ∩ M_Q)(F)`.

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, registered
  as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page). The unnumbered
  shifted-cutoff identity on p. 13 defines `Γ'_Q(H, X)` by inversion. Equation (2.1) gives its
  alternating-sum formula. Lemma 2.1 on p. 14 bounds the support of `H ↦ Γ'_P(H, X)` in
  `𝔞_P/𝔞_G` uniformly for `X` in a compact set. On pp. 16–17 Arthur substitutes the
  shifted-cutoff identity into the truncated trace-kernel distribution and regroups the sum
  over `P(ℚ) \ Q(ℚ)` into a kernel integral on the Levi quotient in (2.2).
- J. Arthur, *An introduction to the trace formula*, in: Harmonic Analysis, the Trace Formula, and
  Shimura Varieties, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12): pp.37–38,
  Siegel sets. Section 13, pp. 70–71, defines rapid decrease and gives Proposition 13.2(a) on
  the rapid decrease of full truncations. The partial truncation `Λ^{T,P_1}` and its sign
  appear on p. 73.
- J. Arthur, *A trace formula for reductive groups I*, Duke Math. J. 45 (1978), 911–952, registered
  as `arthur-1978-trace-formula-reductive-groups-I` (PDF page = printed page − 910): p.936, in the
  proof of Lemma 5.1, representatives of `P(ℚ) \ G(ℚ)` moving `x` into `ω 𝔖 A_P(ℝ)^0 K`, with `ω`
  compact in `N_P(𝔸)` and `𝔖` a Siegel set of `M_P(𝔸)¹`, the shape of the charts in step 3; §6,
  p.941, the Siegel sets `S^{P_1}(T_0, ω)` and the covering `G(𝔸) = P_1(ℚ) S^{P_1}(T_0, ω)`.

For the product of automorphic forms on the unfolded quotient, the estimate combines the
bounded relative support of `Γ'`, the separate relative rapid-decay theorem and moderate growth
of the untruncated form.
