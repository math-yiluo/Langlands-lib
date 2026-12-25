# Completing labels before choosing the comparison

The theorem `starChosenSteps` proves `StarChosenStepsStatement`, which
assembles the four branches of the scalar induction of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3), §§7.2–7.6, with the same universe parameters and
hypotheses. The hypothesis on chosen rows applies only to cases whose
Weil labeling is surjective. The proof therefore first replaces every
case by a surjectively labeled one with the same scalar data, and then
uses one chosen row for all branches.

## Completing the labeling

Fix a case `c` of `StarPacketCase` over `starScope L G (A.domain _)`.
The place equality `c.inRange.2.1.1` identifies the label type of the
irreducible basis at the place of `c.T.base` with `A.P.Label`, so the
hypothesis `W ≃ A.P.Label` gives an equivalence `a` from `W` onto that
basis. Let `F` be the finite set formed by the GL label `c.X.block` and
the labels `c.blocks.label j` of the inducing blocks. Both `a` and the
given embedding `c.blocks.basis` are injective on `F`, so
`Equiv.Perm.exists_extending_pair` gives a permutation `σ` of the basis
with `σ (a x) = c.blocks.basis x` for every `x ∈ F`. The equivalence
`b = a.trans σ` agrees with `c.blocks.basis` on `F`.

Replace the embedding of the realization `c.blocks` by `b`. Among the
fields of `StarCaseRealization`, only `gl` and `weil` mention the
embedding, and they evaluate it at `c.X.block` and at the labels
`c.blocks.label j`, all in `F`; so both survive. The result is a
realization `R c` whose embedding is surjective. The case `full c`
is `c` with `blocks := R c`; its key, presentation, marked occurrence and
scalar data `c.X` are those of `c`.

## The four branches

For each case choose `row c` in `StarChosenRow` at `full c`, using the
hypothesis on surjectively labeled cases. Every field of
`StarPacketSteps` at `c` depends only on `c.X`, which equals
`(full c).X`, so the row's data at `full c` give the fields at `c`. Set
the parabolics of `c` to be those of `row c`. Let `T` and `D` be the
Jacquet table and the comparison of `row c`.

- *Initial case.* If `c.X` is almost supercuspidal for these
  parabolics, the branch input `initial` gives initial table inputs, an
  ordinary row and the same-table implication. Then
  `StarPacketInitialStatement`, applied to the shape and direct sum
  statements, the Weil spectrum lemma, the presentation `L.presents`,
  the previous derivative property of `T`, and `D`, gives the equation.
- *Derivatives.* Otherwise `StarCaseData.Derivatives` is witnessed by
  the derivative system of `T` and the occurrence of `D`. Its criterion
  is the Jacquet criterion of `StarJacquetRules`, applied to the
  spectrum of `T` with the generator square property `TableOcc.gen_sq`
  and the top condition of `T`. The first witness comes from the branch
  input `first`. The formula for the values is `D.values` applied to the
  length parities of `c`.
- *Even branch.* For a chain in case A, the implication `packetA` of
  `StarStepLemmas` gives the reduction `Smaller`. Its inputs are the
  Jacquet criterion and ascent rule, the step A statement, the initial,
  raw and Jacquet zeta statements of `StarCaseCLemmas`, the expansion,
  tensor, Weil spectrum, block and segment statements, `T`, `D` and the
  branch input `even`.
- *Odd branch.* For a chain in case B, the implication `packetB` gives
  the reduction `Smaller`. Its inputs are the Jacquet criterion and odd
  rule, the case B step and sum statements, `T`, `D`, the previous
  derivative property and the branch input `odd`.
- *Mixed branch.* For a chain in case C, the range condition
  `c.inRange.1.1` says that the group of the key of `c` is `G` or has
  strictly smaller degree. In the first case the packet input of `G`
  applies directly. In the second, its part on groups of smaller
  degree gives both components of `L.PacketInput` at the smaller group,
  using transitivity of the degree order. The implication `packetC`,
  given the case C lemmas, `L`, this packet input and the lift from the
  branch input `mixed`, gives `StarPacketMixed` as the second component
  of its conclusion.

These give the fields of `StarPacketSteps` on the whole domain,
including cases whose original labeling is not surjective.
