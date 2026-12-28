# Survival of a rational matching class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153, restricts the pairs \((y,X)\) by requiring the rational conjugacy class of \(y\eta y^{-1}\) to meet the twisted hyperspecial set of the Levi. The results here concern the rational diagram points of `PositionedDiagram.Matching`.

`twistIndex` chooses one pair in the full fibre over \(\delta\) and takes its first index. `twistIndex_eq` compares any two choices by composing their rational conjugacies and using separation of the twist representatives. `twistIndex_congr` shows that this index depends only on the rational class of \(\delta\).

`retained` tests the torsion representative of that index against the Levi unit. By `retained_iff_survives` the same test works on every pair in the full fibre. The equivalence `Full.restrictEquiv` between the restricted pairs and the surviving full pairs then proves `retained_iff`, identifying retention with nonemptiness of the restricted fibre.

Write \(h\) for the number of surviving twists and \(m=[Z_M(\delta)(F):M_\delta(F)]\) for `diagramIndex`. In the retained case `retained_count` uses `multiplicity` and `allFibreEquiv` to prove \(m\ne 0\), \(m\mid h\), and equality of both fibre sizes with \(h/m\). In the discarded case `discarded` proves that the restricted fibre is empty and every ambient rational conjugate misses the twisted hyperspecial set. No converse to the latter support exclusion is required.
