# The local descendant as a component

In *A stable trace formula II. Global descent formulas*, §1, pp. 11–12,
Arthur works on the component containing the semisimple part and uses
the preimage of its connected centralizer. To use a distribution basis
of a global $K$-group $H$ on this preimage, fix a tuple $k$ of local
components of $H$. `LocalDescendant q x k` specifies homomorphisms into
the ambient components at all places of $S$. At each place the map is a
monomorphism representing the same subgroup functor as `descendantι`.
This asks for equality on all test schemes over the local field. It is a
hypothesis about the groups alone. The central datum, heights, characters
and distribution normalizations require separate comparisons.

`inclusion` applies these maps to local sections. Monicity gives
injectivity. By the representing condition, its local ranges equal the
images of the corresponding descendant inclusions. These images project
to the full centralizer because their projections factor through the
neutral subgroup. Thus the product maps into the lifted centralizer.
The kernel characterization in `LocalLifts` then gives a map to the kernel
of the component projection, and every kernel element has a preimage by
choosing preimages at the individual places. This yields the group
isomorphism `pointsEquiv`. The theorem `inclusion_conjugate` follows by
cancelling the isomorphism with its inverse and computing conjugation in
the kernel. In particular the isomorphism transports the actual ambient
conjugation on the descendant.
