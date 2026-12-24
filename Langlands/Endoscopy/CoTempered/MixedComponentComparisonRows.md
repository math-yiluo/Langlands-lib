# Mixed inner comparisons with component temperedness

`MixedComponentComparisonRowsStatement` gives a conditional form of the packet induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–137. It specializes to case (4c) of Lemma 7.2.3 over the local Weil group. It combines the two inner alternatives of `MixedInnerAlternative` with the component formulation of the tempered input. The conclusion includes `StarPacketMixed` for the original case and the original scalar equation. In particular the smaller rank, the specialization and commutation of the diagram, and the implication between equations are part of the conclusion.

`MixedPlane.ComponentComparisonRows` records normalizations for a pair of smaller keys and separates two possibilities for the inner tempered induction.

* For an ordinary inner presentation, `ComponentOrdinaryRows` asks for the existence inputs, a `MixedComponentScalar.FamilyRow` and the order and realization comparisons of `MixedComponentLift` at realized counts. The comparisons use the same choice of inducing packet, Jacquet table and two standard modules.
* For the split plane the inner comparison is only required for the empty remainder, marked length one and $d=t=2$. `Conditions.ComponentRows` uses the weight on the identity component in its realization of the plane packet.

The hypotheses include the key and presentation constructions, lift and packet lemmas, tensor catalog and range inputs, binary parameter and packet comparisons, the smaller packet hypothesis, component temperedness and the two types of rows in the indicated coordinates. The assertion does not supply the analytic comparisons in those rows or assume general temperedness modulo the full center on a split plane.
