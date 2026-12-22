# A bounded degree for twisted Levi charts

For a twisted Levi chart \(L\) with image \(\widetilde M(F)\) in
\(\widetilde G(F)\), define
\[
 V_L=\bigcap_{y\in\widetilde M(F)}
          \ker(d\operatorname{Ad}_\alpha(y)-1)
       \ \subset\ \operatorname{Lie}(G)(F),
 \qquad d_L=\dim_F V_L.
\]
`fixedLie` uses the tangent submodules of the scheme fixed subgroups,
and `fixedDegree` takes the dimension of their intersection. This is
an internal choice of degree for the filtration argument motivated by
Moeglin and Waldspurger, I.4.2, pp. 76–78. Only the ordering of rational
twisted Levi charts is needed here. No identification of the degree
with the dimension of a particular split torus is assumed.

## Recovering the chart

Over a field of characteristic zero, `fixed_of_tangent` shows that
an endomorphism fixing the differential of a cocharacter \(\chi\)
fixes \(\chi\). Pull its fixed subgroup back along \(\chi\). The
equalizer of the two morphisms from \(\mathbf G_m\) represents this
subgroup by a closed immersion, since the ambient group is affine.
It is smooth by `affineCartierSmooth`. The hypothesis puts every
dual-number tangent vector of \(\mathbf G_m\) in its tangent
submodule. Smooth closed subgroup equality in the connected group
\(\mathbf G_m\) now gives the whole group.

For a defining cocharacter of \(L\), the differential lands in \(V_L\)
by [`mem_chart_iff`](TowerSeparation.md). Consequently, if the adjoint
of a rational twisted point acts trivially on \(V_L\), it fixes the
cocharacter itself. Applying the same chart test in reverse gives
`mem_chart_of_fixes`.

## Ordering by dimension

If \(g^{-1}\widetilde M(F)g\subseteq\widetilde N(F)\) in twisted
notation, `map_fixedLie_le` sends the fixed space of the second chart
into that of the first by \(d\operatorname{Int}(g)\). This follows
from the conjugation square for twisted adjoints. Hence \(d_N\le d_M\),
and all degrees are bounded by the dimension of the ambient Lie
algebra for a group locally of finite type.

When the dimensions agree, that inclusion of vector spaces is an
equality. For every point of the second chart, conjugation back
therefore produces a point whose adjoint fixes the whole first
space. `mapsInto_inv_of_degree_eq` applies the recovery result to
obtain the reverse chart inclusion. Thus strict inclusion forces
strict inequality of degrees.

`LeviTowers.withDegree` replaces the degrees in a tower by these
dimensions. `DistinctAt p` requires every representative rationally
conjugate to the chart at \(p\) to equal \(p\). Under this hypothesis
`ordered_withDegree` proves `OrderedAt p`. With `CompleteAt p` and
`LeviSemisimpleDescentStatement`, `separated_withDegree` then gives
both orbit restrictions on interior rows.
