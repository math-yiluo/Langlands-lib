# The steps of Langlands–Shelstad Theorem 3.7.A, with a Weil-type group

Module `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), Theorem 3.7.A and its proof (pp. 28–29).

The module states, in the namespace `Langlands.Endoscopy.TransferFactor.Weil`, the steps of LS's
proof of Theorem 3.7.A for the factor
$\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$ of a quasi-split group, and the
implications between them. The fixed data are those of
`Weil.IsQuasiSplitTransferData` (module
[`WeilRelativeStatements`](WeilRelativeStatements.md)), the conditions that the Weil group $W_F$ with
its map $W_F\to\Gamma$ satisfies.

Every statement here has a namesake in the namespace `Langlands.Endoscopy.TransferFactor`, in the
module listed below. The two have the same binders and the same conclusion. They differ in two
points only:

- the hypothesis on the fixed data is `Weil.IsQuasiSplitTransferData` instead of
  `IsQuasiSplitTransferData` (module `RelativeStatements`);
- a statement that is an implication between statements refers to the statements of this module,
  and `DeltaZeroIndependenceReductionStatement` concludes `Weil.DeltaZeroIndependenceStatement`.

The auxiliary definitions keep their modules. They are `IsChoiceTransport` and `CentralizerLeImage`
(`TransportSteps`), `aDataChangeFactor` (`ADataChange`) and `IsChiEmbeddingCoherent`
(`ChiEmbeddingCoherence`), and none of them involves the fixed data. The docstrings are those of
the namesakes, with `Weil.IsQuasiSplitTransferData` in place of `IsQuasiSplitTransferData`. The
Markdown pages of the namesakes' modules explain each statement and its source in LS.

The module states the steps and the implications and proves nothing.

## Statements about admissible choices

| Statement | Namesake's module | Content (LS 1987) |
|---|---|---|
| `ChoiceCentralizerLeTorusStatement` | [`ChoiceCentralizer`](ChoiceCentralizer.md) | the centralizer of `γ_T` in `G(K)` lies in `T(K)` for admissible choices |
| `DeltaIChoiceValueEqStatement` | [`DeltaIUniqueness`](DeltaIUniqueness.md) | every value of Δ_I at admissible choices is `deltaI` |
| `DeltaIIITwoChoiceValueEqStatement` | [`DeltaIIITwoUniqueness`](DeltaIIITwoUniqueness.md) | every value of Δ_III₂ at admissible choices is `deltaIIITwo` |
| `DeltaIIITwoChoiceCocycleClassStatement` | [`DeltaIIITwoCocycleClass`](DeltaIIITwoCocycleClass.md) | §2.5–§2.6, §3.5: every function `a` with `IsDeltaIIITwoCocycle` is a 1-cocycle of `W` in `T̂`, and two such differ by a coboundary |
| `DeltaIIITwoChoiceCoherenceStatement` | [`ChiEmbeddingCoherence`](ChiEmbeddingCoherence.md) | §2.6: the χ-data embeddings of `ᴸT` in `ᴸG` and in `𝓗` are coherent |
| `EndoscopicCentralizerLeTorusStatement` | [`TransportSteps`](TransportSteps.md) | the centralizer of `γ_H` in `H(K)` lies in `T_H(K)` (§1.3) |
| `DeltaZeroTorusTransportStatement` | [`TransportSteps`](TransportSteps.md) | under the centralizer conditions, two admissible embeddings are related by isomorphisms of tori over `F` satisfying `IsChoiceTransport` |
| `DeltaZeroAlongTransportStatement` | [`TransportSteps`](TransportSteps.md) | along such isomorphisms, the embedding data of `c'` carry admissible choices with the same Δ_II and Δ_IV and with the values of Δ_I Δ_III₁ and Δ_III₂ of `c` (Lemmas 3.2.B, 3.3.B, 3.4.A, §3.6) |
| `DeltaZeroTransportStatement` | [`RelativeSteps`](RelativeSteps.md) | transport step of the proof of 3.7.A |
| `DeltaZeroSplittingChangeStatement` | [`RelativeSteps`](RelativeSteps.md) | change of `s_T`, Borel subgroups and Γ-splittings |
| `DeltaZeroADataChangeStatement` | [`RelativeSteps`](RelativeSteps.md) | change of a-data |
| `DeltaZeroChiDataChangeStatement` | [`RelativeSteps`](RelativeSteps.md) | change of χ-data |
| `DeltaIADataChangeStatement` | [`ADataChange`](ADataChange.md) | Lemma 3.2.C: `deltaI` changes by `aDataChangeFactor` |
| `DeltaIValueADataChangeStatement` | [`ADataChangeValue`](ADataChangeValue.md) | Lemmas 3.2.C, 3.2.D for the values of Δ_I |

## Implications

| Statement | Namesake's module | Implication |
|---|---|---|
| `DeltaZeroTransportReductionStatement` | [`TransportReductionStatement`](TransportReductionStatement.md) | `ChoiceCentralizerLeTorus → DeltaIChoiceValueEq → DeltaIIITwoChoiceValueEq → EndoscopicCentralizerLeTorus → DeltaZeroTorusTransport → DeltaZeroAlongTransport → DeltaZeroTransport` |
| `DeltaZeroChiDataChangeReductionStatement` | [`ChiDataChange`](ChiDataChange.md) | `DeltaIIITwoChoiceValueEq → DeltaIIITwoChoiceCocycleClass → DeltaZeroChiDataChange` |
| `DeltaZeroADataChangeReductionStatement` | [`ADataChange`](ADataChange.md) | `DeltaIADataChange → DeltaZeroADataChange` |
| `DeltaIADataChangeFromValueStatement` | [`ADataChangeValue`](ADataChangeValue.md) | `DeltaIChoiceValueEq → DeltaIValueADataChange → DeltaIADataChange` |
| `DeltaZeroIndependenceReductionStatement` | [`RelativeSteps`](RelativeSteps.md) | `DeltaZeroTransport → DeltaZeroSplittingChange → DeltaZeroADataChange → DeltaZeroChiDataChange → Weil.DeltaZeroIndependenceStatement` |

Each name in the last column stands for the statement `…Statement` of this module, at the same
universe `u`.

## Why the statements are restated

The hypothesis `IsQuasiSplitTransferData` of the namesakes cannot be satisfied: its field
`correspondence` fails at non-toral group schemes, as the Scope of
[`ToralRelativeStatements`](ToralRelativeStatements.md) shows at $T=\mu_4$. So the namesakes hold
for no data. Over `Weil.IsQuasiSplitTransferData` the steps say what LS prove.

The namesakes `DeltaIIITwoEmbeddingTransportStatement` and
`DeltaZeroSplittingChangeReductionStatement` (module [`SplittingChange`](SplittingChange.md)) have
no counterpart here. The first says that a change of the Γ-splittings in admissible choices is
realized by conjugation in $\hat G$ and in $\hat H$. Under `IsLGroupSplitting` alone this fails,
for example at the solvable group described in
[`WeilRelativeStatements`](WeilRelativeStatements.md), where a change of the dual torus by
$s_\alpha$ is not realized by any element. When $\hat G$ and $\hat H$ are pinned dual groups, as in
`Weil.IsQuasiSplitTransferData`, the transport rests on the conjugacy of Γ-splittings (LS (2.6.1),
(2.6.2); `Cover.PinnedDualGroup.SplittingConjugacyStatement`). For that, the Γ-splittings of both
choices have to be pinned splittings for the same section. That comparison of pinnings concerns the
splitting step alone and is not stated in this module.
