# A normalized tower for the chosen packet splitting

`Langlands.Endoscopy.CoTempered.packetCuts` proves
[`PacketCutsStatement`](PacketCuts.md). Fix a splitting $S$ with counts $N$
for the local presentation $p$. If `AdmitsCuts` holds for $S$, there is a
`Tower` whose top presentation models $S$, whose merged general linear
operators are normalized, and whose one-block stages satisfy the prescribed
tests $H$.

## What a prepared stage supplies

`Prepared.facts` first considers a presentation $P$ of arbitrary length $t$.
Unpacking `Prepared` identifies $P$ with a packet stage. Apply
[`PacketStageStatement`](PacketStage.md) to its normalization and its given
action. This gives generation, residual data by the residual scalar formula,
trivial permutations for $t\leq 1$, and a model identifying the stage with
the local splitting. The first part of [`localTower`](LocalTowerProof.md)
transfers the pairing condition in `Realizes` across this model to give
`P.Restriction`. The first part of [`StagePathsStatement`](StagePaths.md)
gives `P.Separated` from multiplicity-freeness of the ambient packet.

The model also identifies the full flip with the reflection at every index
when $t=1$. Keeping this implication at variable length lets `Prepared.single`
specialize to one block and take the index $0$. Together with the test on
the same splitting and the triviality of its permutations, the resulting
identity gives `SingleStage`. The lemma retains restriction for use when
this presentation is the outer stage of a cut.

## Induction on the number of blocks

`ClosedUnderCuts.tower` constructs a tower for every member of the collection,
proving `GLNormalization` and `Covered` together. The lower level stays fixed
while the upper level can change.

* For zero blocks, `Tower.empty` uses generation, residual data, restriction
  and trivial permutations. Both conditions on the tower are vacuous.
* For one block, `Tower.single` needs only the `SingleStage` conclusion for
  coverage. There is no merged general linear operator to check.
* For $t+2$ blocks, cut off the last block. Closure gives normalized permutation
  data $Q$, an inner presentation $I$ of length $t+1$, an outer presentation
  $O$ of length one, and `StageMaps P I O`. The two presentations share the
  intermediate level and both belong to the collection. The second part of
  `StagePathsStatement` uses separation of $P$ and restriction for $O$ to
  recover `Stages P I O` from the maps, including the paths through the
  intermediate packet and the factorizations of the given inclusions.
  Apply the induction hypothesis to $I$. In `Tower.more`, normalization
  combines that of $Q$ with that of the inner tower, and coverage combines
  `SingleStage` for $O$ with coverage of the inner tower.

Finally apply the induction to the specified root `J.stage N F S`.
Membership in the collection supplies a prepared presentation but does
not identify its witnesses with the original packet data. Applying
`PacketStageStatement` directly to the root data gives a `TowerModel`
for $p,N,S$ itself. This model and the tower just constructed witness
[`HasTower`](LocalTower.md).

## Source and scope

This is the tower construction behind the reduction to a maximal parabolic
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §6.2,
Lemma 6.2.1, pp. 104–105 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The existence of the prepared collection, the comparison maps at each cut,
the merged general linear normalization and the one-block tests enter
through `AdmitsCuts`. The implication from these tests to the reflection
equations is a separate hypothesis in the local scalar reduction.
