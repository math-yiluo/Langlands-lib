# Connected split even orthogonal maximal parabolics

Fix $m>0$ and a root $z$ of $X^2-d$ over a finite extension $K$ of $\mathbb Q_p$. The split form has dimension $2m+2$. This is the split even special orthogonal case of AGIKMS Appendix C.1, with coefficient field $K$ for the general linear blocks.

`Split.Node m` consists of the common dimensions $1,\ldots,m-1$ and two additional nodes. `Split.side z` identifies these two nodes with $z$ and $-z$ in the binary plane. `Split.nodeFlag` assigns the corresponding common space or maximal isotropic completion. This description also works in dimension four, with just the two completions.

`Split.nodeLevi` and `Split.nodeModel` select the appropriate common or terminal model. `Split.standardFlags` uses one wing chart for all nodes. The equality `wingWeight_spec` factors each cocharacter through this torus, and `wing_standard` proves containment of the generic parabolic. Each node admits a separating point by the shear constructions in `EvenOrthogonalSeparatingPoints`. There are $m+1$ nodes, meeting the split rank bound on the number of simple relative roots. The standard flag recognition theorem now accounts for all standard maximal types.

`Split.maximal_iff` identifies the maximal proper rational parabolics on points with the conjugates of the indicated stabilizers. `Split.rationalParabolics` provides their rational realization, and `Split.normalizedComparison` gives the connected normalized comparison for the full system. `Split.nodeData` and `Split.nodeComparison` retain the chosen standard Levi coordinates for any specified node.
