# The transport step of Langlands–Shelstad Theorem 3.7.A: the reduction (statement)

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), Theorem 3.7.A and its proof (pp. 28–29), with Lemmas 3.2.B (p. 22), 3.3.B (p. 24),
3.4.A (p. 26), the remark before Lemma 3.5.A (p. 27) and §3.6 (p. 28).

The module `Langlands.Endoscopy.TransferFactor.TransportReductionStatement` states one
proposition, `DeltaZeroTransportReductionStatement`, and does not prove it.

## `DeltaZeroTransportReductionStatement`

The proposition is the implication

`ChoiceCentralizerLeTorusStatement → DeltaIChoiceValueEqStatement →
  DeltaIIITwoChoiceValueEqStatement → EndoscopicCentralizerLeTorusStatement →
  DeltaZeroTorusTransportStatement → DeltaZeroAlongTransportStatement →
  DeltaZeroTransportStatement`,

all at the same universe `u`. Its conclusion `DeltaZeroTransportStatement` (module
`Langlands.Endoscopy.TransferFactor.RelativeSteps`) is the transport step of the proof of LS
Theorem 3.7.A for quasi-split `G`. For data satisfying `IsQuasiSplitTransferData`, strongly regular
`γ_G` and two admissible choices `c`, `c'` for `(γ_H, γ_G)` (`IsQuasiSplitChoice`), the embedding
data of `c'` carry remaining choices (`a`-data, χ-data, `s_T`, root data with bases, the
embedding `T̂ → Ĝ` and the root homomorphisms) that are admissible and give the same `Δ_0` as `c`.

The six hypotheses are propositions of the Library:

* `ChoiceCentralizerLeTorusStatement` (module `Langlands.Endoscopy.TransferFactor.ChoiceCentralizer`):
  for strongly regular `γ_G` and admissible choices, the centralizer in `G(K)` of the image
  `γ_T ∈ T(F)` of `γ_H` lies in `T(K)`, for the maximal torus `T` of the choices.
* `DeltaIChoiceValueEqStatement` (module `Langlands.Endoscopy.TransferFactor.DeltaIUniqueness`):
  every value of `Δ_I` for admissible choices (`IsDeltaIValue`) equals the value of the function
  `deltaI` used in `deltaZero`, which picks one value by `Exists.choose` (LS §3.2 with
  Lemma 2.3.A).
* `DeltaIIITwoChoiceValueEqStatement` (module
  `Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`): the same for `Δ_III₂`
  (`IsDeltaIIITwoValue` and the function `deltaIIITwo`; LS §3.5 with (2.6.1) and (2.6.2)).
* `EndoscopicCentralizerLeTorusStatement`, `DeltaZeroTorusTransportStatement` and
  `DeltaZeroAlongTransportStatement` (module `Langlands.Endoscopy.TransferFactor.TransportSteps`):
  for admissible choices the centralizer of `γ_H` in `H(K)` lies in `T_H(K)`; under the
  centralizer conditions, for `h, h' ∈ G_sc(K)` conjugating `γ_G` to `γ_T` and `γ_{T'}` there are
  isomorphisms `T ≅ T'`, `T_sc ≅ T'_sc` and `T_H ≅ T'_H` over `F` satisfying
  `IsChoiceTransport`; and along such isomorphisms there are remaining choices for the embedding
  data of `c'` that are admissible, give the same `Δ_II` and `Δ_IV` as `c`, make every product of
  `Δ_I` and `Δ_III₁` values for `c` such a product for the new choices, and keep every `Δ_III₂`
  value for `c`.

This follows LS's argument. LS transport all the data of `c` to the embedding data of `c'`
along `Int(h' h⁻¹)` (proof of Theorem 3.7.A). They then note that each factor is unchanged:
Lemma 3.2.B for `Δ_I`, Lemma 3.3.B for `Δ_II`, Lemma 3.4.A for `Δ_III₁`, the remark before
Lemma 3.5.A for `Δ_III₂` and §3.6 for `Δ_IV`. The uniqueness hypotheses are needed because `Δ_0` is
built from the functions `deltaI` and `deltaIIITwo`, which pick values by `Exists.choose`. The
transport steps give relations between values, not between these chosen terms. For `Δ_III₁`, the
module `Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof` proves the corresponding
uniqueness (`deltaIIIOneValueEq`, a proof of `DeltaIIIOneValueEqStatement`). Its hypothesis that
the centralizer of `γ_T` lies in `T` is what `ChoiceCentralizerLeTorusStatement` supplies.
