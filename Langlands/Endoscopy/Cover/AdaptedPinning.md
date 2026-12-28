# Adapting the simple root maps of a subgroup

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§3.1, pp. 45–46, chooses the simple root vectors of the endoscopic dual
group from the weak Chevalley system of the ambient dual group. The
following derived statement gives the corresponding choice in matrix
coordinates once the tori have been identified.

`AdaptedPinningStatement` uses fields $F,K$ with an $F$-algebra structure
on $K$, a group scheme $H$ over $F$ with affine, locally finite type
structure morphism, and Galois pinning data $d$ over $K$. A finite reduced
split pairing $P$ on its torus, with base $b$, specifies the ambient root
datum. The ambient matrix L-group $L$ over a group $W$ has a pinned dual
realization $D$, simple Tits lifts $h$ and a matrix family $Z$ satisfying
`IsWeakChevalley h Z`. A subgroup $B$ of `L.group` has `IsDualGroupData`
for $d$, a map $q:W\to\operatorname{Aut}_F(K)$, the same torus embedding
$j$ as $D$ and root maps $y$.

There is one point $t$ of the common dual torus such that the maps
$y'_i=\operatorname{Ad}(j(t))\circ y_i$ still satisfy `IsDualGroupData`
with the same $B,d,q,j$. For every simple index $i$ of $d$, there is an
ambient index $k$ with the same coroot in the common lattice and
$$
y'_i(1)\in\{Z_k,Z_k^{-1}\}.
$$
Here $1$ denotes the additive parameter one. This is `IsAdaptedAtOne`.
The assertion concerns the simple maps for the given base and assumes
the subgroup and its initial dual group data.
