# The third factor in the auxiliary L-group and the relative character

`PositionComparisonStatement` links Construction 3.3.1 to the comparison of
three embeddings on pp. 66–68 of Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2. It is a torus calculation with the maps
and sections already chosen. It takes `RelativeSectionsStatement`, its two
character and evaluation inputs, and the law `TorusComparisonAt` from the
torus of a z-pair as hypotheses.

The two maps $g,h$ land in a group $B$ over $W$ with the same embedded dual
torus $j$, self-centralizing in the kernel. Their twists satisfy
$t_G/t_H=t_r/t_x$. The torus extension $P$ has dual map $f^*$
(`analyticPull f`). The statement uses an injection $i:A\to B$ and a
homomorphism $\xi:A\to C$ modeling the endoscopic subgroup and the
auxiliary embedding. They carry a dual torus $j_A$ to $j$ and $j_1 f^*$
respectively, with $j_1$ injective. Write $g_w=g(1,w)$ and $h_w=h(1,w)$.
The image of a lift of $h_w$ through $i$ under $\xi$ must be
$j_1(u_0(w)^{-1}) h_0(w)$, where $u_0$ is the correction parameter of the
comparing character. In the notation of p. 67, $u_0=r_1^{-1}$ on this torus.

For any $r_G,r_H$ whose quotient is a parameter $r$ of the difference of
root covers, `IsAuxiliaryRatio` asks for lifts $y_w$ of $g(r_G(w),w)$ and
compares the two twisted images in $C$ by
$$
j_1(f^*r_H(w))h_0(w)=j_1(a(w))\xi(y_w).
$$
The statement gives a unique function satisfying this relation and shows
it is an ordinary continuous cocycle. The associated character under $J$
restricts to $\lambda^{-1}$ on the kernel of $P$. The root character, the
relative character of the untwisted maps (common to all their dual torus
conjugates) and the comparing character on the auxiliary pullback are unique
for their parameters. Together with $J(a)$ they satisfy `IsToralComparison`,
which includes the identity of prime factors on all compatible lifts and
their kernel laws for every genuine pinning function and scalar normalization.
