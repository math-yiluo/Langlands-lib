# The ordinary and split-plane comparison families

`MixedHeadFamilyStatement` is a derived step in applying the standard-module argument of [AGIKMS](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–137, to case (4c) of Lemma 7.2.3. The mixed presentation has a tempered GL factor. Removing the mixed summand gives two tempered keys $x,z$. In the exceptional split-plane case the change from $x$ to $z$ need not be a presentation in the table.

Fix a smaller mixed pair `P`, a diagonal presentation `p`, maps `Rows` at $x,z$, and `SelectionData` for the two families of standard modules. The latter includes the matching and induction data at both ranks, the signed residual packet comparison, and the identification of the positive operator on the relevant packet. Assume the indicated rank changes, temperedness of the larger diagonal parameter, `Series` for the smaller one, the standard range, binary temperedness, the packet and component tempered hypotheses, and the component Jacquet system with the specified segment. The statement uses the comparison, selection and tempered-row reductions listed as its first hypotheses.

The conclusion is a `MixedHead.Prepared` with both standard comparisons and the full selection table result for the residual comparison. The partial parameters use the very same residual diagonal key and group identification. The ambient comparison restricts the marked generator to the corresponding inner generator whenever the placement satisfies `Rows.Aligned`.

Two constructions specify exactly how the data enter the scalar argument. Both take a signed `MixedAubert.Comparison` on the chosen counts and reordering equivalences for the standard modules.

* `Prepared.ordinary` uses a realized inner presentation and `surjection_of_reordering`. It gives `MixedComponentScalar.FamilyRow`, including the quotient maps and the outside-support Jacquet vanishing on the specified occurrence.
* `Prepared.plane` takes a specified weight on the split plane. It gives `MixedPlane.ComponentRow` with this weight and the reordering for the smooth induction of the torus character. The decomposition of this induction belongs to the subsequent binary argument.

In both constructions the selection input is `result.input` and the larger comparison is `choices.A`. The order and Jacquet products at a selected occurrence and the return to the original scalar equation are separate steps.
