# The weak-term integral from its regularization

This file proves `commonLeviWeakIntegralIdentity_of_regularized`: the two analytic
statements of `RationalSemistandardWavePacketWeakRegularization`,
`CommonLeviRegularizedWeakIntegrabilityStatement` and
`CommonLeviRegularizedWeakLimitStatement`, imply
`CommonLeviWeakIntegralIdentityStatement`. This is the passage from the regularized
integrals `X^w(ε)` to `X^w` in Waldspurger's proof of Proposition VI.4.1(ii)
(printed pp. 310–311): with the bound and the almost-everywhere limit (8) of the inner
integrals,

`X^w = lim_{ε→0⁺} X^w(ε) = lim_{ε→0⁺} ∫_O Y(ω, ε) dω = ∫_O lim_{ε→0⁺} Y(ω, ε) dω`.

## Notation

Fix the data and hypotheses of `CommonLeviWeakIntegralIdentityStatement`: a unit `τ`
with `τⁿ → 0`, a component `t`, an index `q` with `q.levi = t.1.levi`, the
normalization hypothesis, a compatible system `lift` of compact Weyl lifts, a section
`v` and a point `m` of `levi q`, and assume that the integrand
`e = commonLeviWeakIntegrand C hindex Q τ t q v m` is integrable for the Haar measure
`μU = subgroupCompactOpenHaar K hK (radical q) _` on `U' = radical q`. Write `μO` for
the orbit measure `GlobalSynthesis.componentOrbitMeasure a ha mu hindex t`.

The Iwasawa factorization along `P̄'` is
`oppositeIwasawaFactorization_of_compactData` applied to the compact datum `d` at the
index of the negated cocharacter of `C.presentation q`; its compact group is `K` by the
second component of `SourceCompactCompatibility`. Write `h` for the resulting
`oppositeIwasawaModulus`, which is positive (`oppositeIwasawaModulus_pos`), and
`f ε` for `commonLeviRegularizedWeakIntegrand` at `ε`.

The Haar measure `μU` is s-finite: `U'` is a closed subgroup of the second countable
group `G(F)` (the local field is second countable by
`localField_secondCountableTopology`), so it is locally compact and second countable.

## The proof

1. **Inner integrals over the orbit.** For every `ε` and `u`,
   `∫_O f ε (u, ω) dω = h(u)^ε e(u)`. Unfolding the definitions, the factor
   `h(u)^ε` does not depend on `ω` and comes out of the integral
   (`integral_const_mul`); what remains is the definition of `e(u)`.
2. **Fubini.** For `ε > 0` the integrability statement makes `f ε` integrable on
   `U' × O`. By `integral_integral_swap` and step 1,
   `∫_{U'} h(u)^ε e(u) du = ∫_O commonLeviRegularizedWeakInner … ε … ω dω`.
3. **Dominated convergence on `U'`.** As `ε → 0⁺` (the filter `𝓝[>] 0`),
   `∫_{U'} h(u)^ε e(u) du → ∫_{U'} e(u) du`
   (`tendsto_integral_filter_of_dominated_convergence`).
   - Measurability: for `ε > 0`, `u ↦ h(u)^ε e(u)` is, by step 1, the integral over
     `O` of the integrable function `f ε`, hence a.e. strongly measurable
     (`Integrable.integral_prod_left`).
   - Domination: for `0 < ε < 1`, `h^ε ≤ 1 + h`, since `h^ε ≤ 1` when `h ≤ 1`
     (`Real.rpow_le_one`) and `h^ε ≤ h` when `h ≥ 1`
     (`Real.rpow_le_rpow_of_exponent_le`). Moreover `h(u) ‖e(u)‖` is the norm of
     `∫_O f 1 (u, ω) dω`, hence at most `∫_O ‖f 1 (u, ω)‖ dω`. So
     `‖h(u)^ε e(u)‖ ≤ ‖e(u)‖ + ∫_O ‖f 1 (u, ω)‖ dω`. The bound is integrable on `U'`:
     `e` is integrable by hypothesis, and the second term is integrable because `f 1`
     is integrable on `U' × O` (`Integrable.integral_norm_prod_left`).
   - Pointwise limit: `h(u)^ε → h(u)^0 = 1`, by continuity of `ε ↦ h(u)^ε` for
     `h(u) > 0` (`Real.continuousAt_const_rpow`).
4. **Dominated convergence on `O`.** The limit statement gives `ε₀ > 0` and `B` such
   that the inner integrals `Y(ω, ε)` are bounded by `B` at almost every `ω` for
   `0 < ε < ε₀`, and converge at almost every `ω` to the scaled Weyl sum
   `sourceWeylScale hG C.presentation hK t.1 • semistandardWeylConjugacySum … ω`.
   Each `Y(·, ε)` with `ε > 0` is a.e. strongly measurable as the integral over `U'` of
   the integrable `f ε` (`Integrable.integral_prod_right`), and the constant `B` is
   integrable for the finite orbit measure. Hence
   `∫_O Y(ω, ε) dω → ∫_O sourceWeylScale • semistandardWeylConjugacySum … ω dω`.
5. **Conclusion.** By step 2 the two limits of steps 3 and 4 are limits of the same
   function on `]0, ∞[`, so they agree (`tendsto_nhds_unique`). Taking the real scalar
   `sourceWeylScale` out of the orbit integral (`integral_smul`) gives the identity of
   `CommonLeviWeakIntegralIdentityStatement`.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
registered as `waldspurger-2003-plancherel`: the proof of Proposition VI.4.1(ii),
printed pp. 310–311 (the regularization `X^w(ε)`, the decomposition (7) and the
conclusion from (8)). Waldspurger obtains the continuity of `X^w(ε)` at `0` from
the uniform convergence given by Lemma II.3.4; the proof here uses dominated
convergence with the integrability at `ε = 1` instead.
