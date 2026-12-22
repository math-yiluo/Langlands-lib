# Separation of the interior of a twisted Levi

The geometric idea comes from Moeglin and Waldspurger, I.1.3, p. 5
and the filtration in I.4.2, pp. 76–78. A regular point which avoids
all smaller Levi spaces must be elliptic in its own Levi. This module
derives a criterion for the two orbit restrictions in
[`Separated`](TowerOverlap.md) from that idea.

## Recognizing a twisted Levi

For [Levi coordinates](LeviCoordinates.md) \(L\) with origin \(z\),
`L.Defines χ` means that the ordinary Levi represents the centralizer
of the cocharacter \(\chi\) in the ambient group and that
\(\operatorname{Ad}_\alpha(z)\) fixes \(\chi\). The invariant
cocharacter of the parabolic gives such a \(\chi\) by
`exists_defining`. For any such choice, `mem_chart_iff` gives
\[
  y\in j_L(M(F))\quad\Longleftrightarrow\quad
  \operatorname{Ad}_\alpha(y)\circ\chi=\chi.
\]
Indeed, translating by \(z^{-1}\) on the right reduces the right hand
condition to membership of \(yz^{-1}\) in the ordinary centralizer.

`regular_of_ambient` takes a regular model at \(j_L(y)\) and
semisimplicity of \(y\) in \(M\). By `fixed_le_levi` the full ambient
centralizer factors through the Levi. The square intertwining the two
adjoint maps and cancellation of the Levi immersion identify this
factorization with the full fixed subgroup in \(M\), on all test
schemes. The commutativity and torus data of the ambient model thus
give the required regular model in \(M\).

`L.mapsInto W g` says that twisted conjugation by \(g\), in the
convention \(x\mapsto g^{-1}x\alpha(g)\), carries every rational
point of the first chart into the second. If it carries a single
elliptic regular point \(j_L(q)\) to \(j_W(s)\), then
`mapsInto_of_elliptic` obtains this entire inclusion. Apply
[`factor_of_elliptic`](EllipticContainment.md) to the ordinary Levi
and use the factor map on \(xq^{-1}\), followed by translation by \(s\).

## Application to a tower

Fix a proper index \(p\) in a local family over a nonarchimedean local
field of characteristic zero. `CompleteAt p` requires the further
charts at \(p\) to represent the centralizers of all noncentral
cocharacters of \(M_p\) fixed by at least one rational twisted point,
up to rational conjugacy of the cocharacter. `OrderedAt p` requires
that an inclusion from \(p\) into \(r\) up to conjugacy implies
\(\deg(r)\leq\deg(p)\), with equality for a representative \(r\)
only if \(r=p\).

Assume `CompleteAt p` and
[`LeviSemisimpleDescentStatement`](SemisimpleRestriction.md).
If a noncentral cocharacter is fixed at an interior point, conjugate
both to make that cocharacter defining for a further chart.
`mem_chart_iff` puts the conjugated point in that chart. Transport the
regular model by conjugation and apply semisimplicity descent and
`regular_of_ambient` there. This gives exactly the smaller regular
point excluded by interiority, proving `elliptic_of_interior`.

With `OrderedAt p` as well, `separated` follows. A return to the same
chart lies in its normalizer by `mem_normalizer_of_elliptic`. A return
to a chart of greater degree or to a distinct representative of equal
degree would give an inclusion by `mapsInto_of_elliptic`, contrary to
the ordering. These conclusions are conditional on the stated
geometric hypotheses.
