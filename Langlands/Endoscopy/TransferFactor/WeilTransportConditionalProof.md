# Langlands–Shelstad Theorem 3.7.A, transport step, Weil-type group: conditional proof

Module `Langlands.Endoscopy.TransferFactor.WeilTransportConditionalProof`.

This module proves `Weil.DeltaZeroTransportConditionalStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements`) as
`Weil.deltaZeroTransportConditional`. The statement says: assume the uniqueness of the `Δ_I` values
of admissible choices (`Weil.DeltaIChoiceValueEqStatement`), the uniqueness of their `Δ_III₂`
values (`Weil.DeltaIIITwoChoiceValueEqStatement`), and the statement that the functions `a` of
Langlands–Shelstad §3.5 are 1-cocycles of `W` in `T̂` with a well-defined class
(`Weil.DeltaIIITwoChoiceCocycleClassStatement`). Then `Weil.DeltaZeroTransportStatement` holds. That
statement says: for quasi-split `G`, strongly regular `γ_G` and two admissible choices `c`, `c'`
for `(γ_H, γ_G)`, the embedding data of `c'` carry admissible remaining choices for which `Δ_0`
equals `Δ_0` for `c`. This is the step of the proof of Theorem 3.7.A in Langlands–Shelstad, *On the
definition of transfer factors*, Math. Ann. 278 (1987), pp. 28–29, in which the admissible
embedding `T_H → T` is replaced by another one.

## Proof

The proof composes Library theorems and adds no argument of its own. It applies
`Weil.deltaZeroTransportReduction : Weil.DeltaZeroTransportReductionStatement` (module
`WeilTransportReduction`) to the three hypotheses and to the following proofs of its other inputs:

- `Weil.ChoiceCentralizerLeTorusStatement`: `Weil.choiceCentralizerLeTorus` (module
  `WeilChoiceCentralizerProof`). For strongly regular `γ_G`, the torus of an admissible choice
  contains the centralizer of `γ_T` in `G(K)`.
- `Weil.EndoscopicCentralizerLeTorusStatement`: `Weil.endoscopicCentralizerLeTorus` (module
  `WeilEndoscopicCentralizerProof`). The torus `T_H` of an admissible choice contains the
  centralizer of `γ_H` in `H(K)`.
- `Weil.DeltaZeroTorusTransportStatement`: `Weil.deltaZeroTorusTransportReduction` (module
  `WeilTorusTransportProof`), applied to `Weil.endoscopicRootCorrespondence` (module `WeilEndoscopicRootCorrespondence`), a proof of
  `Weil.EndoscopicRootCorrespondenceStatement`. This gives the isomorphisms `φ : T ≅ T'`,
  `φ_sc : T_sc ≅ T'_sc` and `ψ : T_H ≅ T'_H` of `IsChoiceTransport`.
- `Weil.DeltaZeroAlongTransportStatement`: `Weil.deltaZeroAlongTransportReduction` (module
  `AlongTransportProof`), applied to `Weil.deltaIDeltaIIIOneTransport` (module
  `DeltaIDeltaIIIOneTransportProof`, a proof of `Weil.DeltaIDeltaIIIOneTransportStatement`) and to
  the hypothesis `Weil.DeltaIIITwoChoiceCocycleClassStatement`. Along such isomorphisms, the
  remaining choices of `c` are carried to admissible choices with the embedding data of `c'`, with
  the same `Δ_II`, `Δ_IV` and transported values of `Δ_I Δ_III₁` and `Δ_III₂`.

## Remaining inputs

The unconditional `Weil.DeltaZeroTransportStatement` follows from this theorem once
`Weil.DeltaIChoiceValueEqStatement`, `Weil.DeltaIIITwoChoiceValueEqStatement` and
`Weil.DeltaIIITwoChoiceCocycleClassStatement` are proved.
