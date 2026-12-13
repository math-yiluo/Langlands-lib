# Proof of the compact-finite constant term principle

The proof uses the [two-input reduction](KPEisensteinConstantTermPrincipleKFiniteStatement.md).
Both continuation hypotheses concern only the compact-finite section domain. In particular,
the proof must obtain vanishing of the non-Borel cuspidal components using data available
for the chosen section `f`.

## Detection

Fix a regularization `G` of `Eis · f` and a direction `e` at a point `ν` of its open domain.
The chamber agreement and meromorphy hypotheses can each be evaluated at `f`.
`isKPFrechetMeromorphic_of_compactFiniteSection` then gives Fréchet meromorphy of this
one family. Applying `kpEisensteinJetCuspidalComponent_of_section_continuation` with
`kpEisensteinSeriesCuspidalComponent` carries cuspidal vanishing from the convergence
chamber to each `lineJet G ν e i` along every non-Borel block parabolic.

The detection statement already assumes smooth metaplecticity of each jet.
`kpBorelConstantTermFiniteSumDetection` now applies to the sequence of these jets. It
turns the pointwise vanishing of the weighted sum of their Borel terms into the pointwise
vanishing of the weighted sum of the jets. This proves `kpEisensteinConstantTermDetectionKFinite`.

## Conclusion

`kpEisensteinConstantTermPrincipleKFinite` applies `kpEisensteinConstantTermPrincipleKFinite_of_inputs`
to `kpEisensteinLocalRegularizationKFinite` and the detection theorem above. Local regularization
supplies the holomorphic family and commutation of line derivatives with the Borel constant
term. Detection lets the reduction divide that family by the auxiliary scalar denominator
and the given denominator `q`, retaining smooth metaplectic values at the zeros.
