# The scalar test on each inducing occurrence

`StarFieldTestsStatement` applies the equation of Corollary 6.5.2 to a
one-factor presentation of an in-range co-tempered parameter. See Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Theorem 6.5.1,
Corollary 6.5.2 and §7, pp. 112–119 and 122–136. This formulation separates
the construction of the packet induction steps from their use at the
chosen occurrence.

Fix a local system with the packet input, common field data, packet
coordinates, the standard parameter range, a labeling of the Weil classes
and `StarPacketSteps` on the corresponding domain. The auxiliary
implications for parameter comparisons, selection, removal and induction
are listed in `StarFieldTestLemmas`.

At a realized system of counts, `StarOneDiagram` asks for standard rows,
the comparison after deleting bad blocks, and `PacketSeries.AtKey` at each
selection in the field domain satisfying the existence hypotheses. This
last comparison concerns the marked module and its own paired operator.
Given normalization and multiplicity freeness of the inducing packet,
there is a scalar test for each inducing occurrence. If the ambient packet
is multiplicity free, the distinguished action holds for every splitting.
The statement leaves the construction of the induction steps and the
analytic and representation data of the marked diagrams as hypotheses.
