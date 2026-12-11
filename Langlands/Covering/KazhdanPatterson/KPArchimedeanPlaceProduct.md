# Products of archimedean inversion arguments

The real and complex places index a dependent family of local fields. The
coordinate measure uses Lebesgue measure at the real places and twice planar
Lebesgue measure at the complex places. Each infinite-place factor of the
cover is the preimage of the corresponding inserted local matrix group.
Two different factors commute because their projections have disjoint support.

`kpArchimedeanCoverProduct` multiplies a finite family in these factors. Its
projection has trivial finite component. Its local component at a selected
place is the local projection of the supplied element, and its local
component at every omitted place is the identity.

`KPArchimedeanPlaceProductStatement` takes an inverse Weyl lift at each
infinite place. The local argument multiplies this lift by the canonical
upper-unipotent lift of the inversion matrix. The joint argument is
continuous and has the usual inversion-coordinate projection at each
place. Continuity of the local upper lift follows from its agreement with
the restriction of the adelic upper splitting. Continuity of the joint
argument then follows from continuity of finite multiplication.
