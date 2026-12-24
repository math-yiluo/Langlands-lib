# From geometric data to the scalar induction models

`StarGeometricModelsStatement` is a reduction for AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.2–7.6. It produces `StarSegmentModels` on one local system, with its chosen common field and Aubert family.

Assume the implications in `StarGeometricLemmas`, the assigned family, the standard range, a tensor catalog and packet coordinates, ordinary determinants, availability of swapped blocks of Arthur length one, a trace on cuspidal supports and bounded Weil models for the segment labels. The even orthogonal groups in range need regular Haar measure, and the tempered packets in range need `EvenAction`.

`StarGeometricData` gives the following data for each marked case with a surjective basis and compatible row labels.

* `StarGeometricTable` uses a tower of Levi models, finite series and nonzero segment models with the specified ranks. It includes determinant signs, Jacquet transfer diagrams with scalar recursion, a one-pair comparison at vanishing odd powers and transfer vanishing for absent blocks.
* On the row with these actual Jacquet multiplicities one choice of parabolics supports the initial comparison, the first derivative model, `StarGeometricWords` and the mixed branch. The words concern the retained presentations on the two recursive paths. The whole-packet model is required at the exceptional even boundary if no smaller retained presentation exists.

The conclusion supplies the shortened keys and the recursive comparisons. The stated transfer, word and other branch inputs are hypotheses of this reduction.
