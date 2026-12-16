# Triangular integration of a joint transfer

Fix a `TriangleMatching` $D$ at one infinite place $w$ and a family $T$ of matching operators with $T_w=D.\mathrm{op}$. For a tuple $x$ of local cover elements, `TriangleMatching.path` replaces the $w$ coordinate by the lift of the powered triangular line with parameters $a,b$ and assembles the tuple in the pure archimedean subgroup.

For a joint spherical test $f$, set $F(y)$ equal to $f$ evaluated with coordinate $y$ at $w$ and the substituted coordinates $T_v.\mathrm{point}(x_v.\mathrm{right})$ elsewhere. Then `TriangleMatching.jointTransfer_triangle` gives
$$
 \int (\operatorname{jointTransfer}(T,f))(D.\mathrm{path}(x,a,b,z))\,dz =
 \left(\prod_{v\ne w}T_v.\mathrm{weight}(x_v)\right)
 \int F(e^{-1}t(a,b,z))\,dz,
$$
where $e$ is `modelIso` and $t$ is `triangle`. Both integrands are integrable for each additive Haar measure on the model field.

Indeed, `jointTransfer_assembly` and the substitution formula for `weightedEval` separate the constant product of the other weights from the transfer of the spherical slice $F$. For integrability along the lifted line, the local transferred test has compact support. Projecting this support and dividing the upper entry by the nonzero scale in the powered triangle places $z$ in a compact set. Continuity then gives integrability. The ordinary integral uses `integrable_triangle`. Extracting the constant product leaves the local integral identity of $D$.
