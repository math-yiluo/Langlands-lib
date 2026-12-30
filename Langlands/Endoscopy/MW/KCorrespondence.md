# Endoscopic correspondence of a real K-triplet

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), I.1.11, pp. 16–17, the components have a
common twisted L-space. A datum on one component serves for all of
them. The endoscopic space stays the same, and the corresponding pairs
form the disjoint union over components. `KCorrespondenceStatement`
realizes this description in the matrix coordinates of I.1.5–8,
pp. 8–12, with the pinned action and norm expressed as in
[MatrixCorrespondence](MatrixCorrespondence.md).

The input is a [real K-triplet](KTriplet.md). The statement supplies a
closed matrix realization at its reference component and a cocycle
representing its class. Every representative gives
[common coordinates](KMatrix.md), including the matrix cocycle and Weil
section, and the following conclusions hold for each datum in these
coordinates.

* There is a quasi-split real group with rational splitting and a closed
  representation of its dual with image the dual subgroup of the datum.
  For each Weil element a lift in the datum implements the pinned action.
* A matrix norm determines the geometric chart. Its map on centers
  gives an induced endoscopic space $U$ with geometric coordinates
  and a Galois-equivariant class correspondence. For any fixed target,
  matching is invariant under stable conjugacy across source components.
* At every real origin $x$ of $U$, the real twist and pointed norm data
  admit transport to all components. The resulting equivalence to
  [the tagged pair set](KSpacePairs.md) sends a pointed pair $(b,p)$
  in component $j$ to $(b x,(j,p))$.

The construction does not assume that $U$ has real points. When there
are none the tagged set is empty by definition. The statement provides
one common realization and makes no uniqueness assertion about the choices
of splitting, matrix representation or chart.
