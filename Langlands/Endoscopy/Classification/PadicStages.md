# Local relations and the two late steps at fixed standard degree

Fix the local Weil group of a $p$-adic field and one `LocalSystem` with group universe $u$ and representation universe $\max(u,h)$. Use `D := L.lateComparisons C` and the component claims `A` of `D`. Only the late predicate of `C` changes. The table, occurrences, labels and operators stay fixed.

At standard degree $N$, `DegreeRows` asks for the [tempered rows](BinaryRows.md), the [mixed construction](GeneralStep.md) at every index of that degree, and the following induction data under the smaller conclusions and the current relations for all parameters. For a non-tempered parameter outside `DistinctGood`, use the [induction catalogue and one-pair charts](ChartInduction.md) if it is co-tempered. Otherwise only the [general linear strings](PadicLate.md) are needed in addition to the mixed construction.

Assume the principles for the tempered rows and the ordinary induction trace formula. At each index $G$ of degree $N$ the conclusions from these data occur in the following order.

1. Obtain `ComponentEarly`. Under `A.Below G` this gives the packet input, the Levi packet conclusions and the component version of the tempered input. Only strictly smaller degrees supply full conclusions.
2. With the smaller conclusions and `A.CoRelations G`, obtain `A.AllParameters G` and unitarizability of every occurrence outside `GlobalCase`. This excludes from the local unitarity conclusion precisely the positive-degree, non-tempered parameters in `DistinctGood`.
3. If `EarlierInput G` is available under the smaller conclusions and `A.AllParameters G`, obtain [both late steps](ComponentLate.md). In particular the smaller conclusions, co-tempered relations and earlier input conditional on all current relations give all the current relations, the late input and unitarity of every occurrence. `EarlierInput` requires the earlier global comparison and its discrete realization only on `GlobalCase`.

For $N=4$ the application to [the mixed plane](MixedPlane.md) for $\mathrm{SO}_5$ includes the failure of both temperedness and co-temperedness. It uses only degree-four rows and the corresponding hypotheses at this index.

This conditional assembly follows the separation of proper induction from discrete global comparison in Arthur, *The Endoscopic Classification of Representations*, Proposition 2.4.3 and §7.4, pp. 417–424, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 3.4.4 and §8.4, pp. 238–241. See AGIKMS, arXiv:2410.13504v3, §§1.6 and 1.10, especially Remark 1.10.6 on postponing unitarity. The early rows, including the restricted comparison and the component temperedness requirements off the binary indices, the co-tempered relations, the induction data and the earlier global realization remain hypotheses. There is no current final spectral comparison or exhaustion hypothesis.
