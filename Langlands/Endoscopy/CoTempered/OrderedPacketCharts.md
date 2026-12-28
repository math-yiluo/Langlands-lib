# Packet charts from the two rational comparison models

`OrderedPacketChartsStatement` gives `OrderedSwap.ChartData` on the degree restriction of a local system. This is an internal reduction for the use of the co-tempered packet swap in AGIKMS, *Local intertwining relations and co-tempered A-packets*, §6 and Appendix B. It combines the ordered comparison with the opposite-induction and assembled-functor treatments of the two cases of the intertwining argument.

## Packet and field data

Use the packet and component-tempered hypotheses, table pairings, the trivial endpoint and the even action on the specified tempered rows. The common field and the Aubert family have row models, a common twist and Weil choices in the indicated degree range. The conclusion uses their restrictions to the degree bound, together with the given smooth duality models and outside representatives on that table. `Lemmas` specifies the auxiliary orbital, induction and analytic comparison statements used in the reduction.

`Data` is taken over the common field with its canonical local topology. It identifies the family duality with the duality of the models. For each row and representative there must be one system of cuts with both the transfer inputs and the original rows. There must also be ordered lift realizations for presentations in range and for the original side of each paired one-block presentation.

## Comparisons

Each outside row uses one `SignedModel`. This consists of a rational realization on the identity subgroup, a matching signed complex, center ranks, an identification of a finite ordered set with the roots, and the corresponding extension system realizing the given smooth models. This gives terminal terms independently of any parabolic presentation. The rational chart and the two cosets also give the measure regularity needed to pass from terms to determinant pairs.

For presentations with swapped general linear blocks and the prescribed residual index, `Compare` is required for every assignment of the residual occurrences. It has two alternatives.

* For a row with an outside representative, use `OrderedAssembled.Comparisons` for its signed model. This retains the comparison of entire inductions and, for one block, the ordinary or componentwise pieces for the full flips.
* In the connected case the rational chart realizes the prescribed dual on labels. `Tests` asks for the two parabolic positions, the nonzero Levi comparison on each assigned pair, and `CosetTest` for the two maps in the one-block case. The test is imposed in every position with the stated translates and Levi coordinates. Outside the one-block case the original parabolic needs a generic model.

These hypotheses keep the analytic identities, the common cuts, and the choices of models explicit. The conclusion supplies the chart data for the component application, including determinant partners, matched inductions and the normalization of the original reflection. It does not assert existence of the analytic inputs or the scalar relation.
