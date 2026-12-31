# Measured coordinates of a regular Lie kernel row

`Langlands.Endoscopy.Tempered.KernelRowCoordinatesStatement` specializes
`EquivariantRowStatement` to the self-dual Cartan measures and Lie
discriminants in an ordinary kernel. This is an auxiliary change of
variables for the comparison of regular orbit coefficients in AGIKMS,
Appendix D.4, p. 189.

Let $F$ be a complete nontrivially normed nonarchimedean local field of
characteristic zero. Let $G$ be an affine group scheme locally of finite
type over $F$, $P$ a Lie kernel for a unitary additive character $\psi$,
and $A$ an orbital row of regular points with ambient group measure
$P.dg$. Take a topological group isomorphism $b:G(F)\to H$ and an
equivariant continuous linear equivalence $L$ from the rational Lie
algebra to a finite-dimensional normed $F$-space $Z$ with an $H$-action.
Use Borel measurable structures on $H,Z$. These types and $F$ are in
`Type 0`. Assume $\beta(Ly,Lz)=P.\mathrm{pairing}(y,z)$ and
$b(u(y))=e(Ly)$ for the two given group-valued coordinate maps.

There exist terms $T_j$ with ambient measure $b_*(P.dg)$ at the images
$Lx_j$ of the row points. For each unit $s$, membership in the closure
of the union of the orbits scaled by $s^{2n}$, $n\geq 0$, is equivalent
to membership in the corresponding closure after applying $L$.
For each linear map $d$ on $Z$ satisfying $d(Lz)=L[x_j,z]$, its
determinant modulo its kernel equals the Lie discriminant at $x_j$.
A `SelfDualMass` comparison for $T_j$ using $\psi,\beta,e,d$ gives
`FrameMass` with the same coefficient on the original term using $u$,
the Cartan inclusion and the kernel measure $P.dZ(x_j)$.

For germs with the same indices, regular labels and dimension parameter,
assume the regular distributions in the new coordinates evaluate on a
test as the original ones do on its pullback by $L$. For every $s$,
regular coefficient function and system of replacement weights, regular
slices for the reweighted $T_j$ give regular slices for the original row
with those same weights.
