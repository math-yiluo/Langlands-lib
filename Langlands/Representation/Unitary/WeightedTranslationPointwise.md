# Pointwise representatives of integrated weighted translations

Module `Langlands.Representation.Unitary.WeightedTranslationPointwise` proves
`Langlands.Analysis.weightedTranslationPointwise`.

Let `(Gp, μ)` and `(X, μX)` be σ-finite measure spaces and `act : X → Gp → X` jointly
measurable, with each `x ↦ act x g` preserving `μX` (no group structure on `Gp` is used). Let
`π : Gp → (L²(X) →L L²(X))` be operators acting almost everywhere by
`(π(g) φ)(x) = h(x, g) φ(act x g)`, with a jointly measurable multiplier `h` and a constant `C`
with `‖h(x, g)‖ ≤ C` whenever `f(g) ≠ 0`, for a measurable integrable weight `f : Gp → ℂ`. If
`g ↦ f(g) • π(g) φ` is Bochner integrable, then the `L²` class `∫ f(g) • π(g) φ dμ(g)` is
represented almost everywhere by `x ↦ ∫ f(g) h(x, g) φ(act x g) dμ(g)`.

The lemma permits a bounded multiplier that changes the `L²` norm. The adelic weighted right
action used in `Langlands.Global.AdelicTemperedCoefficients` has multiplier
`h(y, g) = (σ(yg) / σ(y))^m`, where `σ` is the quotient logarithmic height. At `m = 0`
the multiplier is one and the action is the unitary right regular action on `L²([G])`.

## Proof

The proof follows the Library's `Langlands.Analysis.integratedTranslationPointwise` (the
unweighted, norm-preserving case), with the multiplier carried along.

1. The product integrand `Φ(x, g) = f(g) h(x, g) φ(act x g)` is strongly measurable, and
   `‖Φ(x, g)‖ₑ ≤ max(C, 0) · ‖f(g)‖ₑ ‖φ(act x g)‖ₑ` by the bound on `h` on the support of `f`.
2. For a measurable set `B` of finite measure, Hölder's inequality
   (`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`) and measure preservation
   (`eLpNorm_comp_measurePreserving`) give `∫⁻_B ‖φ(act x g)‖ₑ ≤ μX(B)^{1/2} ‖φ‖₂` for each `g`.
   Tonelli (`lintegral_lintegral_swap`) bounds `∫⁻_B ∫⁻ ‖Φ‖ₑ` by
   `max(C, 0) μX(B)^{1/2} ‖φ‖₂ ∫⁻ ‖f‖ₑ < ∞`, so `Φ` is integrable on `B × Gp`.
3. Both sides are integrable on finite-measure sets, and their set integrals over each such `B`
   agree: the left side is the inner product with the indicator of `B`
   (`L2.inner_indicatorConstLp_one`), which passes inside the Bochner integral
   (`integral_inner`); the hypothesis on `π` identifies each `π(g) φ` on `B`; Fubini
   (`integral_integral_swap`) exchanges the integrals.
   `ae_eq_of_forall_setIntegral_eq_of_sigmaFinite` concludes.

## Provenance

Standard Fubini argument for integrated representations; a weighted variant of the Library's
`integratedTranslationPointwise`.
