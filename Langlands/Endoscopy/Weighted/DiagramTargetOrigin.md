# An integral point of the twisted target

`DiagramCentralCocycle.targetOrigin` chooses a point of the endoscopic twisted space whose reference coordinate belongs to `unramifiedUnit D.N`. The input is any coordinate satisfying `RationalH`. In particular, the starting point need not be integral, regular or semisimple.

This is a consequence of the central cocycle conditions and the integral Lang equation in `DiagramWeylLangReduction`. For diagram Frobenius \(\sigma\) and a starting coordinate \(\varepsilon\), the defect \((\sigma\varepsilon)^{-1}\varepsilon\) is the inverse of the central image of the cocycle at \(\sigma\). Tame torsion and `unramifiedCentralTorsion` put it in the unramified integral subgroup. Local constancy on the compact Galois group gives a finite orbit, so a positive power of Frobenius fixes \(\varepsilon\). The reversed twisted product of the defect over this period telescopes to one.

Lang's equation now supplies an integral \(b\) with the same defect. Frobenius fixes \(b\varepsilon^{-1}\), and inertia fixes both factors by integrality over the unramified extension and triviality of the cocycle on inertia. The stabilizer of the ratio is closed by local constancy. Hence `diagram_closedSubgroup_eq_top` gives Galois invariance of the ratio. Centrality then gives the required twisted Galois equation for \(b\).
