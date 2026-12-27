# Transfer factor normalization comparisons on the Weil domain

Module `Langlands.Endoscopy.TransferFactor.WeilNormalizationStatements`. These are the
comparisons of the ordinary quasi-split terms underlying Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer* (2012), (5.1.1)–(5.1.2) and §5.5.
They use the [Weil fixed-data predicate](WeilRelativeStatements.md), with a continuous dense
map, pinned dual groups and the correspondence laws only for tori. The five `choiceDelta…`
terms of [NormalizationStatements](NormalizationStatements.md), and the variants defined
in [Whittaker](Whittaker.md), are unchanged.

Fix a strongly regular `γ_G` and an admissible choice `c` for `(γ_H, γ_G)` and `D`.

- `Weil.DeltaIIITwoDComparisonStatement` compares `Δ_II Δ_III₂,D` with the inverse of
  `Δ_II Δ_III₂`. The proposition uses the product equality to `1` and assumes `c.invChi`
  admissible. The origin is the cancellation of the χ-data changes in LS Lemmas 3.3.D and
  3.5.A, with `Δ_III₂,D(c) = Δ_III₂(c.invChi)⁻¹` and the inversion of the root character
  product.
- `Weil.DeltaZeroInverseDatumStatement` compares the LS product for `D' = (H, s⁻¹, ξ)` at
  an admissible choice `c'` with `Δ_I⁻¹ Δ_II Δ_III₁⁻¹ Δ_III₂ Δ_IV` at `c`. The inverse
  is on the Tate–Nakayama terms of LS §§3.2, 3.4, whose endoscopic element is inverted.
- `Weil.DeltaZeroDPrimeProductStatement` assumes both sets of hypotheses and states
  `Δ_{D,0}(c) Δ_0(D', c') = Δ_IV(c)²`, the product of the two comparisons.

The products here are before Whittaker normalization. The common epsilon multiplier in
`IsWhittakerNormalizedD` and `IsWhittakerNormalizedPrime` is not evaluated by these
propositions. The twisted transfer-factor terms are not identified with the ordinary terms.
Scope: nonarchimedean `F`, quasi-split `G`, standard endoscopy with `𝓗` an L-group, and
admissible choices supplied in the hypotheses.
