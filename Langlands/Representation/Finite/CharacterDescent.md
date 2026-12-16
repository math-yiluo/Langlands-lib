# Descent of character spaces

Let $q:H\to G$ be a surjection of groups. Let $V$ and $W$ carry
representations $\rho$ of $G$ and $\tau$ of $H$ over a field $K$.
In `Langlands.FiniteCharacter`, `IsInvariantPullback q ρ τ j` says that
$q$ is surjective and that the linear map $j:V\to W$ is injective with

$$
 j\rho(qh)=\tau(h)j,\qquad \operatorname{im}j=W^{\ker q}.
$$

For any character $\chi:G\to K^\times$ these equations give a linear
map `IsInvariantPullback.pull` on the simultaneous character spaces,

$$
 j_\chi:V_\chi\longrightarrow W_{\chi\circ q},\qquad v\longmapsto j(v).
$$

`CharacterDescentStatement` asserts three properties.

1. There is a unique linear equivalence with underlying map $j_\chi$.
2. Suppose $\sigma$ and $\delta$ are automorphisms of $G$ and $H$ with
   $q\delta=\sigma q$ and $\chi\sigma=\chi$. Let linear automorphisms
   $F$ of $V$ and $E$ of $W$ satisfy $F\rho(g)=\rho(\sigma g)F$,
   $E\tau(h)=\tau(\delta h)E$ and $jF=Ej$. Then $j_\chi$ intertwines the
   restrictions of $F$ and $E$ to the indicated character spaces.
3. Given another such pullback $k:W\to U$ for a surjection $r:L\to H$
   and a representation of $L$ on $U$, the composite $kj$ has the same
   properties for $qr$, with $(kj)_\chi=k_{\chi\circ q}j_\chi$.

These assertions require neither finite groups nor finite-dimensional
spaces. The scalar field may have arbitrary characteristic.

## Relation to lattice quotients

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), pp. 139–140, especially Proposition 8.1.13 on p. 140,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

For a Frobenius-stable refinement $\Lambda'\subset\Lambda$ of full rank,
the map from the finer quotient to the coarser one gives the direction
of $q$ on components. Pullback on compactly supported cohomology in a
fixed degree goes from the coarser quotient to the finer one. For a
character trivial on $\Lambda$, its character on the finer quotient is
the composite with $q$. The inverse of the displayed equivalence gives
the direction of the canonical isomorphism in Proposition 8.1.13.

The algebraic assertion extracts the consequence of descent to
kernel-invariants. A vector of character $\chi\circ q$ is automatically
fixed by $\ker q$, so its unique lift along $j$ can be tested on lifts
of elements of $G$. Applying this to the quotients requires geometric
descent and the equivariance of the actual pullback maps.
