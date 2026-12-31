# A common table for the first derivative and the two recursive words

`StarFamilyBranchStatement` combines the first derivative test in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.2.3 and the even and odd reductions of §§7.4–7.5. It concerns a single `StarPowerRow` and a choice of parabolics on its inducing group.

Assume the assigned Aubert family, the tensor catalog, packet coordinates and ordinary determinants, availability of swapped blocks of Arthur length one, the compatible cuspidal trace and bounded Weil representations of the segment labels. The admissible table has an actual Jacquet tower with segment labels and ranks compatible with the attached representations.

Outside the almost supercuspidal case assume the following comparisons on this table.

* `StarFirstOccurrence` gives the matched parabolics and the exponent comparisons for the assigned occurrence.
* Vanishing of transfer for absent blocks holds at every occurrence.
* `StarGeometricWords` gives the two word comparisons on smaller presentations and the whole-packet comparison at the even boundary.

The conclusion gives a first derivative model outside the almost supercuspidal case and `JacquetRecursion` on this very row. The recursion has two implications with the same restriction. The initial and mixed cases of the scalar equation are separate.
