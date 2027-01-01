# Compact subgroups in the even special orthogonal group

For the rational model of $\mathrm{SO}_{2m+2}$ with discriminant $d$ over a
$p$-adic field, `compactSpan.even` proves that compact subgroups generate the
matrix group whenever $m>0$ or $d$ has no square root in the field. This
is an auxiliary calculation for residual factors in the comparison of
unramified characters in AGIKMS, arXiv:2410.13504v3, §§1.7–1.8 and 2.1–2.3.
The rational coordinates agree with the model of §§1.2 and A.3.

For $m>0$, `evenPairing` realizes the rational symmetric pairing as a
bilinear form. The polar form of its quadratic map is twice that pairing.
This gives nondegeneracy and recovers preservation of the pairing from
preservation of the quadratic map. The faithful map `evenUnderlying` uses
`Comparison.specialEquiv` to forget the matrix coordinates. A proper
isometry whose square is one therefore lifts to a group element whose square
is one. Each lift belongs to a finite cyclic subgroup. The result follows
from `orthogonalInvolutions.proper` in dimension $2m+2\ge 4$.

For $m=0$, `plane_norm` rewrites the isometry equation in the matrix
coordinates as preservation of $x^2-dy^2$. There are no other coordinates,
so every matrix and its inverse preserve the norm-integral lattice for a
nonsquare $d$. Thus the group lies in its compact subgroup `normModel`.
The split plane is excluded because its special orthogonal group is a split
torus with a nontrivial valuation.
