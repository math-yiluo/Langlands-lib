# The selected intertwining integral in local coordinates

`KPSelectedIntertwiningIntegralStatement` expresses the selected-place part of
an adelic intertwining integral as a product-measure integral in place-first
coordinates. The domain on the adelic side requires each entry to be integral
outside the selected finite set \(S\). The additive adelic measure has
covolume one. The local product uses Lebesgue measure at the real places,
twice Euclidean area at the complex places, and additive Haar measures giving
the integer rings volume one at the places in \(S\). There is one copy of each
local measure for each inversion of \(w^{-1}\). The scalar on the local
integral is \(c_K^{-|\operatorname{Inv}(w^{-1})|}\), where \(c_K\) is the
covolume of the integer lattice for the indicated archimedean measures.

The cover is constructed from restricted-product cocycle data over a number
field, with a commutative coefficient group killed by \(n>0\).
`kpSetIntegralSelectedIntertwining` assumes that the local covers are
topological groups, that the lifted levels are open at almost all places,
and that each covering projection is a local homeomorphism. It also assumes
a homomorphic lift of \(\operatorname{GL}_r(K)\) whose projection is the
rational embedding into the adelic group.

The identity holds for any function continuous in the adelic quotient
topology of the cover, any flat parameter and Weyl element \(w\), and any
two elements of the restricted product of local covers. The selected
factor uses the restrictions of these two elements to the archimedean
places and \(S\), together with the lift of the selected part of the
unipotent coordinates.

`kpSetIntegralSelectedIntertwining` inserts the selected coordinates into
adeles with zero at the other places. Multiplication by the selected-place
idempotent gives the same adelic coordinates before and after the insertion.
The rational lift identifies the cover map of the unipotent local family
with the continuous canonical adelic unipotent lift. Continuity of the
adelic projection, group operations and flat deformation then gives a
measurable kernel in the selected coordinates.
The finite-family Haar comparison evaluates the integral grouped by inversion.
The measure-preserving regrouping then gives the place-first integral. Both
sides use totalized Bochner integrals.

This change of variables applies the Haar normalization of Kazhdan and
Patterson, *Metaplectic forms*, Proposition II.1.2, pp. 109–110, to the finite
selected part of the integral.
