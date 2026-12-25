# Matching the rows used for induction

`starMatchedSteps` proves [StarMatchedStepsStatement](StarMatchedSteps.md)
with the same universe parameters. It uses the implications collected in
`StarMatchedLemmas`. For a local system $L$, a group index $G$ and the given
hypotheses, it constructs `StarPacketSteps` on the restricted system
$R=$ `StarBounded.cut G.degree L` with the restricted field
$F=$ `StarBounded.field G.degree A`.

## Reduction to one chosen row per case

The first part of [StarBoundedInputsStatement](StarBoundedInputs.md), taken
at the bound $N=G.\mathrm{degree}$, turns the packet input of $L$ at $G$ into
the packet input of $R$ at $G$. This is the only use of the packet input of
$L$.

Apply [StarChosenStepsStatement](StarChosenSteps.md) to $R$, $G$, $F$ and
the label type $W$. Its implications come from the fields `initial`,
`shape`, `direct`, `rules` and `steps` of `StarMatchedLemmas`. The given
equivalence between $W$ and `A.P.Label` serves as the equivalence with
`F.P.Label`, since `StarBounded.field` keeps the label data `P` of $A$.
What remains is a `StarChosenRow` for each case $c$ in the restricted scope
whose Weil labeling `c.blocks.basis` is surjective.

## Labels, operators and the matched row

Fix such a case $c$. Apply [StarMatchedRowStatement](StarMatchedRow.md) to
the original system $L$, the Jacquet criterion `rules.criterion`, the
tempered input, the pairings, the spectral comparison in range, $A$, $U$, the
row models and the label equivalence. These hypotheses are used only here.
At $c$ the statement gives labels $Z$ of type `StarRowLabels` and the
following fact: every `StarTableData` $Y$ on the table labels `Z.M` has a
`StarMatchedRow` for $c$, the restricted family `StarBounded.family U`, $Z$
and $Y$.

Give the extension field of the case the topology of
`fieldData c.X.D.factors.F c.X.D.factors.E`, as in `StarBranchModels`. The
hypothesis `StarBranchModels` at $c$ and $Z$ supplies operators $Y$ on these
labels, and a matched row $H$ exists for this $Y$. The row provides one
Jacquet table `H.T`, its preceding derivative rule `H.previous`, one swap
`H.D` and one permutation `H.perm`. Applied to $H$, `StarBranchModels`
gives one parabolic system $P$, the initial comparison under the almost
supercuspidal hypothesis, and `StarRecursiveModels` for $c$, $P$, `H.T` and
`H.D`.

The chosen row is $(P,\ H.T,\ H.\mathrm{previous},\ H.D)$. Its branch inputs
come from [StarRecursiveModelsStatement](StarRecursiveModels.md) with the
fields `models`, `shape` and `direct`, the Jacquet criterion, the same
$P$, `H.T`, `H.D` and `H.previous`, and the recursive models. The initial
and recursive arguments therefore use the same parabolics, table and swap.
That statement still requires the initial branch under the almost
supercuspidal hypothesis.

## The initial branch

Assume $c$ is almost supercuspidal for $P$. The branch models give operator
families $N$ and $I$ with an `InitialBranchComparison` for $c$, $P$, `H.T`,
`H.D`, the segment labels `Z.Z` and the permutation `H.perm`. Apply
[StarInitialBranchStatement](StarInitialBranch.md) with these data and its
hypotheses as follows.

* Every key of the table of $R$ at `G.extension` is presented, by the
  field `presents` of $R$. `StarBounded.cut` takes this field from $L$.
* The preceding derivative rule is `H.previous` and the block trace
  catalog is `Z.catalog`.
* The action `JacquetHead.Action H.D.dual H.perm` of the permutation,
  whose inverse realizes the duality of the swap, is the field `H.action`
  of the matched row.
* For a tempered key $x$ and field coordinates $e$, the required
  `InitialTemperedLabels H.T c x e` unfolds to `TemperedBlockLabels` for
  the labels `H.T.L`. The equation `H.labels : H.T.L = Z.M` rewrites these
  labels as `Z.M`, and `Z.tempered` supplies them.
* In good type the ambient comparison of the matched row gives a
  `JacquetAmbient` for `H.T` and `H.D`. The proof discards its
  identification with the assigned ambient row.
* The initial comparison does not depend on the hypothesis, which is
  already assumed.

The conclusion gives the initial table inputs, the ordinary row and, in good
type, the same-table comparison, as `StarRecursiveModelsStatement`
requires. This completes the chosen row and hence the proof.

## Source

The assembly follows the induction for equation (⋆) of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.2–7.6,
pp. 122–136. The degree restriction and the choice of labels before the
Jacquet operators belong to the table formulation.
