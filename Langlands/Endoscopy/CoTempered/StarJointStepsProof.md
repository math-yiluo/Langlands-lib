# Proof of the joint induction steps

The theorem `starJointSteps` proves `StarJointStepsStatement` at all of its
universe parameters. The statement is the conditional assembly of the packet
induction steps of §§7.2–7.6 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3). The proof combines the
hypotheses bundled in `StarJointLemmas`, the matched rows and the data that
`StarJointModels` gives on the restricted system `StarBounded.cut G.degree L`,
by means of the Library declarations `FirstWitnessRealization.ofSpectrum`,
`JacquetModelA.even`, `JacquetModelB.odd`, `JacquetInduction.modelA` and
`JacquetInduction.modelB` and Mathlib's `Equiv.Perm.exists_extending_pair`.

## Extending the labeling

Fix a packet case `c` of the restricted system. Its range condition identifies
the Weil labels of the case with `A.P.Label`, so the given equivalence
`W ≃ A.P.Label` becomes an equivalence `a` from `W` to these labels. The Weil
labeling `c.blocks.basis` of the case is only injective. Let `F` be the finite
set of labels consisting of the distinguished GL block `c.X.block` and the labels
`c.blocks.label j` of the blocks of the residual parameter. Mathlib's
`Equiv.Perm.exists_extending_pair`, applied to the restrictions of `a` and
`c.blocks.basis` to `F`, gives a permutation `σ` of the Weil labels with
`σ (a x) = c.blocks.basis x` for all `x ∈ F`. The composite `b = a.trans σ` is an
equivalence that agrees with `c.blocks.basis` on `F`.

Replace `basis` by `b` and keep the other fields of `c.blocks`. The fields `gl`
and `weil` involve `basis` only at `c.X.block` and at the labels
`c.blocks.label j`, so they carry over by the two agreements. The resulting case
`d` has the same `X`, key, presentation and marked occurrence as `c` and a
surjective labeling. All conclusions below are about `d.X`, which is `c.X`.

## The common parabolics

The matched row statement `lem.matched`, applied to `d` and its surjective
labeling, gives row labels `Z` and a matched row for every table of Jacquet
operators on `Z.M`. `StarJointModels` at `d` and `Z` supplies such a table `Y`,
hence a matched row `H`, and at `H` a single choice of parabolics `P` together
with the four data of the statement. This `P` serves all clauses of the case.

* **Almost supercuspidal case.** `InitialBranchComparison` goes into
  `lem.initialBranch` with the segment labels `Z.Z`, the row's permutation and
  action, its predecessor property, the catalog of `Z`, the tempered labels (rewritten by the label
  equality `H.labels`) and the ambient row of `H`. `lem.initial` turns the result
  into the scalar equation `c.X.D.Equation`.
* **Derivatives.** Otherwise `StarFirstModel` gives the first witness, and
  `FirstWitnessRealization.ofSpectrum` together with the Jacquet criterion
  `lem.rules.criterion` on the row's spectrum gives
  `StarCaseData.Derivatives`. The values on the selected occurrence come from
  the parity of lengths in `d`.
* **Case (a).** `lem.packetA` reduces the clause to the hypothesis of
  `JacquetModelA.even`. For each actual ascent `τ`, `JacquetRecursion.even`
  gives either a Jacquet induction with the original data and the outside
  condition or the endpoint alternative `JacquetEndpoint.Boundary`. In the first
  case `JacquetInduction.modelA` builds the model. The endpoint alternative is
  passed to `JacquetModelA.even` unchanged.
* **Case (b).** `lem.packetB` reduces the clause to the hypothesis of
  `JacquetModelB.odd`. At the predecessor, `JacquetRecursion.odd` gives a Jacquet
  induction and the outside condition, and `JacquetInduction.modelB` with the
  Weil family of the blocks and the predecessor property of the row builds the
  model.
* **Case (c).** The clause of `StarJointModels` already states `StarPacketMixed`
  for `d.X = c.X` and is used as it is.

Finally `choose` selects these parabolics and clauses for every case and gives
the fields of `StarPacketSteps`.
