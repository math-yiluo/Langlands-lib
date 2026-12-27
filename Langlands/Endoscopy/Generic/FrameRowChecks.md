# A numerical criterion for finite orbital row identities

`FrameRowChecksStatement` applies to the compact open indicator tests
`RowChecks R a`. The group is locally compact and second countable with
a two-sided Haar measure and acts continuously on a locally compact,
Hausdorff, totally disconnected space. Use a finite family of rows
$R_i$ with coefficients $a_i$. Index all their terms by pairs $w=(i,k)$,
write $A_w$ for the corresponding term and $p_w$ for its orbit. Orbits
may occur repeatedly and are assumed closed.

Assign a nonzero frame coefficient $r_w$ to each term. For any two terms
on the same orbit assume a choice of $h$ with $A_w.x=h^{-1}A_v.x$ and
local coordinates on their stabilizers as in `FrameOrbitTransportStatement`
for the identity automorphism. Thus the charts are conjugate by $h$ near
zero and give frame masses $r_w,r_v$ relative to the same coordinate
measure. The charts and coordinate space can depend on the pair.

The indicator conditions hold if and only if for every $v$,
$$
\sum_{w=(i,k)\, :\,p_w=p_v} a_i\,\frac{A_w.\mathrm{weight}}{r_w}=0.
$$
This is an internal consequence of frame comparison and separation of
closed orbits. With all masses one, the equations simply collect the
weighted terms on each orbit. The same criterion applies separately to
the three finite row combinations in `PrincipalRowGeometryStatement`
when their orbits and measures satisfy the stated assumptions.
