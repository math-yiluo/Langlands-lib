# Proof of the reduction of the orbital integrals of discrete series coefficients

Module `Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalReductionProof`.

The theorem `discreteSeriesCoefficientOrbitalReduction R` proves
`DiscreteSeriesCoefficientOrbitalReductionStatement R`: the five statements
`DiscreteSeriesCoefficientDecayStatement` (S6.7), `DiscreteSeriesExistenceStatement` (S6.1),
`RegularOrbitalWeightIntegrableStatement`, `EllipticOrbitalWeightStatement` and
`SquareIntegrableCoefficientSelbergStatement` imply `DiscreteSeriesCoefficientOrbitalStatement`
(S13.3). The three parts of S13.3 are proved separately, for `R` of inner type, a Haar
measure `μ` on `⁰G`, an irreducible discrete series `π` with the split component acting by
`(χ a)⁻¹`, and `x`, `d` with `IsNormalizedInverseCoefficient`; throughout
`b = R.normalizedInverseCoefficient π x d`, so `b(g) = d ⟪x, π(g⁻¹) x⟫`.

## Results and proofs

- `integrable_orbit_normalizedInverseCoefficient` (convergence at regular elements). Choose
  Iwasawa coordinates (`RealReductiveGroup.nonempty_iwasawaCoordinates`, module
  `IwasawaCoordinatesExist`). `RegularOrbitalWeightIntegrableStatement` gives `r ≥ 0` for
  which the orbit function of `w_r = Ξ (1 + σ)^{-r}` at `γ` is integrable, and
  `norm_normalizedInverseCoefficient_le` (module `DiscreteSeriesCoefficientBound`, from
  S6.7) gives `‖b‖ ≤ C w_r`. `integrable_twistedOrbitFunction_of_norm_le` concludes.
- `elliptic_normalizedInverseCoefficient` (the elliptic set). By
  `normalizedInverseCoefficient_inv`, the kernel is
  `b(x⁻¹ y⁻¹ x) = conj b(x⁻¹ y x)`, with the same norm as `b(x⁻¹ y x)`. The first part of
  `EllipticOrbitalWeightStatement` gives `r` with `x ↦ w_r(x⁻¹ y x)` integrable for elliptic
  regular `y` and its integrals bounded on compact subsets of the elliptic regular set;
  with `‖b‖ ≤ C w_r`, `integrable_conj_of_norm_le` gives the integrability of the kernel and
  the bound `C M` for its absolute integrals. The second part of the statement, applied to
  the continuous function `b`, whose order-zero seminorms are finite
  (`nu_normalizedInverseCoefficient_lt_top`), gives the continuity of
  `y ↦ ∫ b(x⁻¹ y x) dμ(x)` on the elliptic regular set, and the integral of the kernel is
  its complex conjugate (`integral_conj`).
- `orbitalIntegralOn_normalizedInverseCoefficient_eq_zero` (vanishing at nonelliptic
  regular elements). The second part of S6.1, applied to `π` with the continuous character
  `χ⁻¹` (`continuous_inv_of_action_eq_smul`), gives a Harish-Chandra module `(ρ, dπ)` of `π`
  with an infinitesimal character. `π` is admissible
  (`RealReductiveGroup.isAdmissible_of_isIrreducible_of_scalar`, module
  `ZeroGroupHarishChandraModule`), so the `K`-finite vector `x` lies in the Harish-Chandra
  space (`harishChandraSpace_eq_kFiniteVectors`). Every `z` in the centre of the enveloping
  algebra acts by a scalar, so the span of the `z · x` lies in the line through `x`, and `x`
  is `Z(𝔤_ℂ)`-finite (`IsEnvelopingCenterFinite`). `π` is unitary on `K ⊆ ⁰G` and
  `g ↦ ⟪x, π(g) x⟫` is square integrable on `⁰G` (`IsDiscreteSeries`), so
  `SquareIntegrableCoefficientSelbergStatement` makes the orbital integrals of
  `⟪x, π(·) x⟫` vanish at nonelliptic regular `γ`. Since `b(g) = d conj ⟪x, π(g) x⟫` on `⁰G`
  (`normalizedInverseCoefficient_inv`), the orbit function of `b` is `d` times the
  conjugate of that of `⟪x, π(·) x⟫`, and the orbital integral of `b` is
  `d conj 0 = 0` (`integral_const_mul`, `integral_conj`).
- `discreteSeriesCoefficientOrbitalReduction` assembles the three parts.

## Sources

The steps follow the sources cited on the page of `DiscreteSeriesCoefficientOrbitalStatement`
(Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
Theorems 5–6, p. 32, Lemma 26, pp. 35–36, and Theorem 11, p. 78); the analytic content is in
the five hypotheses, and the proof only combines them.
