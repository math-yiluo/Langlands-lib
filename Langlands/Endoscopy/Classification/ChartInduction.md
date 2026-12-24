# A residual induction criterion in parabolic coordinates

Fix a $p$-adic field and a local system over its Weil group. The group universe is $u$ and the representation universe is $\max(u,h)$. For an index $G$, `InductionCatalog` on its tower combines packet coordinates and the ordinary determinant condition with the [tensor catalogue](TensorCatalog.md) used in [PadicLate](PadicLate.md). The identifications of the index Weil groups with the coefficient field Weil group have continuous inverses. The general linear models in the given operators must come from the catalogue rows with the indicated determinant compatibility.

These data give both `TowerStrings` and `StandardRange`, with `PairRemoval` at every key in this tower. For the next conclusions assume the ordinary induction trace formula and the smaller conclusions for $G$. At a key of $G$, `OnePairCharts` requires a trivial split endpoint, second countability and unimodularity of the target and the following data.

* On one-block presentations, take product coordinates for the parabolic model already used by the intertwining operators, with unimodular factors.
* For a proper one-pair induction whose block fails conjugate self-duality, use a [residual chart](ResidualCharts.md), with second countable unimodular factors. This includes finite length, the linked tests and the determinant support conditions at both keys.

The chart clauses apply with any nonarchimedean group instance on the target. The conclusions are the residual induction formula, normalization on one-block presentations and `ResidualInput`. Finally the current relations for all parameters of $G$ imply positive induction and unitarity for every occurrence at the given key if it is non-tempered and outside `DistinctGood`.

This combines the proper induction of Arthur, Proposition 2.4.3, and Mok, Proposition 3.4.4, with the presentation convention in AGIKMS §1.10. The general linear positivity input comes through the centered strings of Tadić, Appendix, Theorem A.8. The criterion in coordinates is a derived sufficient condition. In particular it leaves the ordinary distribution formula, the geometry and the comparisons in the charts explicit. It requires no discrete globalization at the current key.
