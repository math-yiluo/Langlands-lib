# The matching map in the rational twisted Levi

In Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, the pairs give points of the twisted Levi. The component
index in the count preceding (2) uses the full and neutral stabilizers
in that Levi. This module returns the matching map and the count to
those coordinates.

## The map

Fix `B₀ : IntegralMatching`, common twists `D₀` and a refinement `J`.
For a pair $q$ consisting of a surviving twist and a class in the
smaller ordinary quotient, take the representative selected by
`J.ordinaryEquiv.symm`. The vector `D₀.vector` includes the central
translation in the common representatives and transports them to
the twist. Write $Z$ for this vector and $y$ for the twist.

`J.factors q` applies `IntegralTwistRow.exists_of_row`. It gives a
rational $u$ lifting $\exp(Z)$ and an integral Levi point $k$ carrying
the rational origin to $y\eta y^{-1}$. `J.leviPhi q` translates the
original Levi origin on the left by $uk$ in Levi coordinates.
`geometric_leviPhi` identifies its geometric image with
$\exp(Z)y\eta y^{-1}$. In the right conjugation convention this uses
`B.conj y⁻¹` for the torsion part. The inclusion of `J.leviPhi q` is
`J.phi q`. Its independence of the refinement follows by injectivity of
the inclusion. `torsion_mem` uses the intersection of the hyperspecial
subgroup with the Levi to put the torsion factor in the ambient coset.

## The locus and its fibres

`IntegralMatching.mem_iff` pulls the diagram locus back along the
geometric Levi chart. The matching parameter and the row realization
give the same rational geometric class. Every point of that class is
in the rational coset by Galois descent in the chart of the rational
origin. Thus faithfulness of the rational chart applies. When an
integral conjugate of the target has been used, equality of its
diagram locus with the original one is the hypothesis `hγ`, supplied
by `IntegralRepresentative.locus` in that construction.

Equivariance and injectivity of the chart identify the full Levi
centralizer with the image of the rational points of the geometric
stabilizer. For a point passing the original diagram test, the
`neutral` field of `DiagramRowModel` identifies the neutral subgroup
in the same coordinates. Relative index is invariant under that group
isomorphism. `IntegralMatching.levi_index` then applies
`index_of_conjugate` to compare with the component divisor in the sum.

`J.leviFibre x` tests conjugacy by the entire rational Levi on the
twisted Levi space. `leviFibreEquiv` identifies it with the fibre
tested after inclusion, since the inclusion intertwines conjugation
and is injective. For any point joined to the original target,
`levi_multiplicity` shows that an empty fibre forces all ambient
conjugates to miss the unit. For a nonempty fibre it gives
\[
  |\phi^{-1}([x])|\,[Z_M(x)(F):M_x(F)]=h,\qquad
  |\phi^{-1}([x])|=h/[Z_M(x)(F):M_x(F)] ,
\]
where $h$ counts surviving twists and the index is nonzero.
`levi_multiplicity_at` specializes to $x=\phi(q)$, where $q$ itself
witnesses nonemptiness.
