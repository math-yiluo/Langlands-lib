# Ordered comparison on component-tempered rows

`componentOrderedSwap` proves `ComponentOrderedSwapStatement`. That statement has
the hypotheses and conclusions of `OrderedSwapStatement`, except that it
assumes the component-tempered input `LocalSystem.ComponentTemperedInput` in
place of `LocalSystem.TemperedInput`. The theorem `swapRealization` assumes
`TemperedInput`, so the proof does not apply it. Instead it builds a
`SwapRealization` from the ordered data `OrderedSwap.Data` and then assembles
`SwapAnalysis` as the proof of `swapRealization` does, using the lemmas
`ArthurPresentation.signed` and `MatchedInductions.comparison` of the module
`Langlands.Endoscopy.CoTempered.SwapRealizationProof`. The
component-tempered input enters only through the two facts in the next
section.

## What the component-tempered input gives

At a tempered key `x` of degree at most `G.degree`, `ComponentTemperedInput`
gives `LocalSystem.Character`, whose last part is ECR2 at `x`. It also gives
`PacketTable.ComponentTemperedSubset`, in which the bijectivity of
`Packet.toSupport` makes the packet multiplicity free. The private lemma
`tempered` extracts these two facts.

## Rows for the ordered Levi transfer

`orderedLevi` (the proof of `OrderedLeviStatement`) needs an
`OrderedLevi.Row` at the residual key of every presentation, for a regular
Haar measure on the residual group. The proof builds these rows as follows.

* Packet action (lemma `action`). Let `x` be an even orthogonal key other
  than split O(0) (`OrderedSwap.Outer`) whose packet is multiplicity free and
  whose group has a regular Haar measure. Then `residualAction` (the proof of
  `ResidualActionStatement`) applied to the fiber data `OrderedSwap.Fibers`
  gives a determinant twist `d` and a packet action `PacketTable.Action x d`.
  The character of the index-two subgroup takes the value `1` on the
  identity component and `-1` off it. The good family has determinant zero
  at `Packet.z` (lemma `detZero`), for the following reason. The bad multiset
  occurs twice in the block expansion of the key, once directly and once
  through `dualConj`. `dualConj` preserves block dimensions, because
  `BlockParameters.dual` at the identity compares the traces of two identity
  matrices (lemma `dualDim`). The degree of an even orthogonal index is even,
  so modulo 2 the good family has even total dimension.
* Tempered row (lemma `temperedRow`). At a tempered key `x` of degree at most
  `G.degree`, use the first branch of `Row`. The parameter is tempered and
  the packet is multiplicity free by the component-tempered input. In the
  outer case the fiber data `Data.fibers` give the packet action, and the
  reflection `I x` gives the shift `OrderedSwap.shift`.
* Assigned row (lemma `assignedRow`). At a co-tempered key `x`, take the
  Aubert row `U.source x`. It is assigned for the duality of `M`, by
  `U.Assigned` and `Data.duality`. The original row of its swap is tempered,
  so its packet is multiplicity free. In the outer case the original key is
  outer too, since the swap preserves the index and the packet group
  (`Swap.packetGroup_eq`). Its packet action, combined with `Data.terminal`,
  gives `SwapDeterminant.Data`. The block equivalences `Swap.Blocks` come from
  the exchange in `Data.rows`, `starCatalog` and `swapLabels` (lemma
  `blocks`). The hypothesis `GroundCompatible` of `starCatalog` follows from
  `StarFieldModels.agrees` and the injectivity of `StarPlace.base`.

## ECR2 on co-tempered keys

Let `x` be a co-tempered key of degree at most `G.degree`. The original
tempered row of `U.source x` satisfies ECR2 by the component-tempered input.
`AubertFamily.endoscopic_of_ordered` turns this into the endoscopic identity
of the Aubert family at `x`. It uses `OrderedAubertStatement`, `starCatalog`,
`swapLabels`, `Data.duality` and the ordered data `Data.rows`. Then
`AubertFamily.endoscopic_iff_ecr2`, under `U.Assigned`, `U.Star` and
`U.Virtual`, gives ECR2 at `x` (lemma `assignedECR`). At `G.key ψ` this is
the first conclusion.

## Presentations in range

Let `p` be a presentation of a key `x` in range. Its residual key is
co-tempered (lemma `residualCo`), for the following reason. By
`PacketTable.coTempered_iff_blocks`, co-temperedness says that every block of
the key sends `((1,d),1)` to the identity. The residual blocks are among the
blocks of `x`. This condition does not depend on the key, since
`BlockModels.compare` conjugates each block representation to the common
model `A.M.rep b`. The degree of the residual key is at most `G.degree` by
`residualBound`.

`Data.operators` gives the parabolic data `OrderedSwap.Parabolic` for `p`.
`orderedLevi` applies to these data together with `OrderedImageStatement`,
`OrderedLiftingStatement`, the trivial endpoint, ECR2 at the residual key
(from `assignedECR`) and the assigned row there (lemma `Parabolic.run`). The
residual group is second countable by `LeviFactors.countRes`, which makes
its Haar measure regular. The result is `ArthurPresentation` for `p` and
`Generic.ProductECR` at the residual key for every `s`. Together with the
co-temperedness of the residual key this is the third conclusion.

## The swap analysis

These presentations, with `Data.duality` and `Data.rows`, give the fields
`duality`, `rows` and `operators` of a `SwapRealization`. For its field
`pairs`, `Data.pairs` gives `MatchedInductions` and, when `p.t = 1`,
parabolic data for the swapped presentation `q`. The residual key of `q` is
the original key of a swap, hence tempered. So `orderedLevi` applies there,
with ECR2 from the component-tempered input and the tempered row. It gives
`ArthurPresentation` for `q`.

The fields of `SwapAnalysis` follow from this realization:

* `lift`: `StarCommonField.ext`.
* `ground`: `indexParameter` gives a key over each index, and
  `StarFieldModels.agrees` at that key identifies the Weil coordinates.
* `dual`: `BlockParameters.dual`, after rewriting with `StarCommonField.rep`.
* `closed` and `component`: the existence and uniqueness parts of
  `fieldComponent`, applied to the exchanges in the ordered rows. For
  `closed` the row is the one at a tempered parameter of `G` fixed by the
  swap, which `indexParameter` supplies.
* `signed`: `ArthurPresentation.signed` applied to the operators.
* `compare`: `MatchedInductions.comparison`. Its simplicity hypothesis on
  `Y.swap.old` is `Swap.old_simple`, applied to the multiplicity-free packet
  of the tempered original row given by the component-tempered input. In the
  one-block case its operator hypothesis is `ArthurPresentation.signed` for
  `q`.
