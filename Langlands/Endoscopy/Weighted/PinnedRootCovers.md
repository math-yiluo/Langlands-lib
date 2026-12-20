# Two pinned covers at a common index

`PinnedRootCoversStatement` compares the coordinates for the two covers in J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 163–170 through (20) (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). It connects the root and lattice description to the pinned diagram used for Lie comparison.

Fix the complete families with pinnings over a characteristic-zero nonarchimedean local field and a finite unramified quotient. At a common index $x$, `CoverAt` uses the pinnings `left` of the selected epsilon Levi and `right` of the induced barred group. It specifies a torus diagram, its root table, the ambient lattice identifications, and the pinnings and actual morphisms of the simply connected derived covers of both groups. The diagram has the given twist and quotient, its two ambient maps are $i,j$, and the second chart identifies the barred lattice. The two covering data are semisimple. For each absolute Galois element one assumes transport of the diagram with the indicated star actions, allowing Weyl corrections as in `DiagramTransport`.

There are two conclusions.

* `Compatible` gives the projection $i\circ j$, both coroot identifications, stability of the two bases, transport for every element of the finite quotient and equivariance of the covering cocharacters. The resulting `covers` retains the given table and ambient diagram.
* `LieDiagram` gives a `DiagramLieData` on the actual pinned groups with both original morphisms. Its torus maps, root table and ambient diagram agree by heterogeneous equality, allowing for the dependence of their types on the pinning data.

These assertions concern the diagram before choosing a transfer or evaluating a Lie parameter.
