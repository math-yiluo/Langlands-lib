# Proof of the reduction of the pairing of discrete series coefficients with tempered characters

Module `Langlands.Representation.RealReductive.DiscreteSeriesCoefficientCharacterPairingReductionProof`.

The theorem `discreteSeriesCoefficientCharacterPairingReduction R` proves
`DiscreteSeriesCoefficientCharacterPairingReductionStatement R`: the statements
`DiscreteSeriesCoefficientDecayStatement` (S6.7), `TemperedCharacterWeightIntegrableStatement`,
`TemperedCharacterTraceOrderZeroStatement` and `XiSquareWeightIntegrableStatement` imply
`DiscreteSeriesCoefficientCharacterPairingStatement` (S13.2). Throughout,
`b = R.normalizedInverseCoefficient π x d`, so `b(g) = d ⟪x, π(g⁻¹) x⟫` on `⁰G`.

## Results and proofs

- `RealReductiveGroup.continuous_cartanLength`. The Cartan length `σ` is continuous on `G`.
  The Cartan decomposition (`cartanDecomposition`) gives a homeomorphism `Φ : K × 𝔭 ≃ G`, and
  `σ(Φ(k, X)) = √(tr(X† X))` (`cartanLength_cartanMap`, the trace being that of left
  multiplication on `𝔸`). This is a continuous function of `X`, and `σ` is its composition
  with `Φ⁻¹`. Continuity of the operations on the finite-dimensional algebra `𝔸` comes from
  its module topology.
- `integrable_normalizedInverseCoefficient_mul_character` (integrability of `b Θ`). Choose
  Iwasawa coordinates (`RealReductiveGroup.nonempty_iwasawaCoordinates`, module
  `IwasawaCoordinatesExist`). `TemperedCharacterWeightIntegrableStatement` gives `r ≥ 0` with
  `Θ w` integrable for `w = Ξ (1 + σ)^{-r}`, and `norm_normalizedInverseCoefficient_le`
  (module `DiscreteSeriesCoefficientBound`, from S6.7) gives `‖b‖ ≤ C w`. The weight is
  continuous and positive (`continuous_sphericalXi`, `continuous_cartanLength`,
  `sphericalXi_pos`), so `b / w` is continuous and bounded by `C`, and
  `b Θ = (b / w) (Θ w)` is integrable (`Integrable.bdd_mul`).
- `discreteSeriesCoefficientCharacterPairingReduction`. The first part of S13.2 is the
  previous result. For the second, suppose `∫ b Θ ≠ 0`; then
  `isDiscreteSeries_of_integral_ne_zero` (module `DiscreteSeriesTemperedPairing`), applied
  with Iwasawa coordinates from `nonempty_iwasawaCoordinates`, shows that `τ` is a discrete
  series, against the hypothesis.

## Sources

The steps follow the sources cited on the page of
`DiscreteSeriesCoefficientCharacterPairingStatement`; the analytic content is in the four
hypotheses and in the module `DiscreteSeriesTemperedPairing`, and this proof combines them.
