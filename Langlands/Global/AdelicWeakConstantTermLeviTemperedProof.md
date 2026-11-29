# Weighted temperedness of weak constant terms on the Levi quotient

`Langlands.Global.weakConstantTermLeviTempered` proves
`Langlands.Global.WeakConstantTermLeviTemperedStatement` in
`AdelicWeakConstantTermLeviEstimates`. Let `M = M_J`, let `ι` be the adelic Levi
embedding induced by `M → P_J → G`, and write `y` for the image in `G(𝔸)` of the
fixed positive split point `x`. The theorem finds `n : ℕ` for which
`(k, [m]) ↦ ψ(y ι(m) k) / σ_[M]([m])^n` is in `L²` for the product of the Haar
probability on `K` and the quotient Haar measure on `M(F) \ M(𝔸)¹`. The
weight is `rationalLogHeight` for `rho` restricted along the Levi embedding,
evaluated using `normOneQuotientInclusion`.

The proof first handles matrix size `N = 0`. The closed matrix embedding makes
`G(𝔸)` a subsingleton, so `n = 0` gives the constant function `ψ(1)`. The
connected reductive Levi has finite norm-one quotient measure, making this
function square integrable.

## Estimates on the Levi chart

For `N > 0`, `fam.exists_leviSiegelAlgebraicSetup` supplies the setup on
`fam.torus J` with the cocharacter `fam.ν`. On this setup,
`exists_normOneSiegelIntegralBound` chooses compact factors `C`, a weak
chamber threshold `t`, a finite set `W ⊂ M(𝔸)¹` of right translates, an
exponent `d₀`, and a finite constant `L`. Write `s w` for a chart point,
where `s` is in the weak Siegel product with torus coordinate `a` and
`w ∈ W`. For any measurable, left `M(F)`-invariant nonnegative function
with majorant `A δ_M(a) r(a)^(-d₀)` there, the integral on `M(F) \ M(𝔸)¹`
is at most `A L`. Here `δ_M` is the minimal Siegel modulus and
`r = siegelRootLogSize` is one plus the sum of absolute simple-root
logarithms. [Fixed-chart integration](AdelicNormOneSiegelIntegrability.md)

`logSquareIntegrableSiegelDerivativeBounds_of_reduction` supplies the
derivative estimate from `adelicLocalL2DerivativeBound` and
`siegelRationalConjugateCounting`. Applying `adelicSiegelConstantTermGrowth`
gives a chamber bound for the constant term of `Φ`. The weak term lies in
its split-component orbit span, so
`hasSiegelChamberGrowth_of_mem_splitComponentOrbitSpan` gives the chamber
bound for `ψ`. Its exponent decomposition selects the terms with zero real
part of the normalized exponent. The estimate for this unitary sum in
`fam.exists_leviSiegelBound_of_chamberGrowth` uses the translation recurrence
along a split-component ray to pass from the ambient chamber to the Levi
chamber. On the same chart, this gives
`‖ψ(ι(s w) y k)‖ ≤ B δ_M(a)^(1/2) σ(s w)^e`, with `σ = adelicLogHeight` for the
restricted representation. The bound is uniform in `k ∈ K` because its set
of right factors is the compact set `y K`. The point `y` centralizes the Levi
by `commute_positiveSplitComponent_levi`, so these are the evaluations in
the target. [Levi chamber estimate](AdelicWeakConstantTermLeviSiegelBound.md)

Write `τ(m) = σ_[M](M(F) m)`. The comparisons
`exists_adelicLogHeight_le_mul_rationalLogHeight` and
`exists_siegelRootLogSize_le_mul_adelicLogHeight` give
`σ(s w) ≤ C₁ τ(s w)` and `r(a) ≤ C₂ σ(s w)` with constants uniform on the
chart. Choose `n = 2 * e + d₀`. Squaring the norm of the weighted function
gives the factor `τ(s w)^(-2*n)`, which is bounded by `τ(s w)^(-n)` since
`τ(s w) ≥ 1`. The lemma `weighted_square_le` applies
`mul_pow_mul_inv_pow_le` at degrees `2 * e` and `d₀` to bound the result by
`D δ_M(a) r(a)^(-d₀)`, with `D = B^2 C₁^n C₂^d₀`.
[Height comparisons](AdelicNormOneSiegelDominatedIntegrabilityProof.md)

## Descent and integration

`IsWeakConstantTerm.isAutomorphicOn` supplies continuity of `ψ` and left
invariance under the parabolic quotient subgroup, which contains the image
of `M(F)`. Thus the numerator descends continuously on the product of `K`
and the norm-one quotient via `InducedInnerProductSesquilinear.continuous_prod_out`.
The quotient height is measurable and at least one, so division by its power
gives an almost everywhere strongly measurable function.

For each `k`, the squared norm of the weighted evaluation, viewed on
`M(𝔸)`, is measurable and left `M(F)`-invariant. The identity
`normOneQuotientInclusion_eq_mk_out` identifies its value on a norm-one
representative with the squared norm on the quotient slice. The chart
majorant yields the same bound `ENNReal.ofReal D * L` for every slice.
`lintegral_prod_le` bounds the product integral by the iterated integral.
Integrating the slice bound over the Haar probability on `K` leaves that
finite bound, and `memLp_two_iff_integrable_sq_norm` concludes the proof.

## Sources

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics
426 (2023), 109107, `delorme-2023-spectral-theorem-langlands`. In the
published PDF, Lemma 3.2(c) and Proposition 3.5 (pp. 11–12) give the chamber
form of tempered growth and its weighted `L²` origin. The Levi estimate is
the function bound associated with Definition 3.7 and Lemma 3.8(ii)
(pp. 13–14), obtained here by the unitary translation recurrence. On the
Levi chart the square of the modulus factor is `δ_M(a)`. Its cancellation
against the inverse-modulus Haar factor implements the integration step of
(2.10) (p. 8) on the norm-one quotient in the Levi pairing (3.7) (p. 15).
