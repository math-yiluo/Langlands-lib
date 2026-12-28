# The lattice sequence of the pinned torus

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§3.1, pp. 45–46, uses the simple roots as coordinates on the adjoint
dual torus in Lemma 3.1.2. `PinnedLatticeStatement` gives the integral
lattice calculation behind those coordinates and the central quotient.

Let $K$ be a separable closure of a field $F$ and $H$ a connected
reductive group over $F$ with affine, locally finite type structure
morphism. Suppose its Galois pinning data $d$ satisfy `IsRationalSplitting`.
Write $T$ for the pinned torus and $T_{\mathrm{sc}}$ for its preimage
in the simply connected cover of the derived group, using `pinnedChoice`
for the presentation. The sequence of geometric cocharacter lattices
$$
0\longrightarrow X_*(T_{\mathrm{sc}})
\xrightarrow{f} X_*(T) \xrightarrow{g} \pi_1(H)\longrightarrow 0
$$
is exact. Here $f$ is `scLatticeMap`, and `latticeProjection` gives $g$
by comparing the quotient for this torus with the fixed presentation
of the algebraic fundamental group.

The Galois action on $X_*(T)$ is locally constant. The simple coroots
lift through $f$ to an integral basis $e$ of $X_*(T_{\mathrm{sc}})$,
with a locally constant permutation action $\pi$ of
$\operatorname{Gal}(K/F)$ satisfying $\sigma e_i=e_{\pi(\sigma)i}$.
The basis with these properties and the permutation action for it are
unique. Thus the simple coroot coordinates for the correcting cochain
refer to the actual preimage torus.
