# The selected diagram in the initial Levi coordinates

`RootFamilySelectionStatement` formalizes a change of torus coordinates for the nonstandard pair in J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 163–170 through (20) (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The coefficient comparison uses the torus of the initial epsilon Levi, while the isogeny also has to be read on the covers of the two selected groups.

Fix a complete root family with its centre geometry and nonstandard centralizers using the given real coordinate map $r$. At a common index $x$, `left` is the epsilon Levi selected by the forward construction. `right` is the induced barred group at the projected lift, and `rightBase` its initial endoscopic Levi. `Covers` gives the two semisimple based data, the root table, ambient diagram, lattice maps, coroot identifications and compatible actions of the finite group in the original coordinates.

`BaseLevis` assumes the following facts about the initial Levis.

* Their coroot sets are exactly the ambient coroots trivial on the respective connected fixed centres, expressed in the indicated torus charts.
* The first cover has a stable Levi and a chamber adapted to this first coroot set.
* The projection between initial Levi lattices respects the actions.

`relabel` postcomposes the first quotient and first cover maps with the first Levi chart. It retains the root matching, labels, divisors and second cover. The asserted `Ready` conditions identify the two Levi sets cut out by the common real directions, verify the coroot images, and give the required action compatibilities. `selected` assembles these facts into `SelectedLeviDiagram` with the original two based data and actions. For **every** `DiagramLeviTransfer` of this diagram the isogeny satisfies `IsDiagramIsogeny` for the original table, including its rational projection identity. Both actions agree with the input actions. The assertion is conditional on the supplied covers and base Levi identifications.
