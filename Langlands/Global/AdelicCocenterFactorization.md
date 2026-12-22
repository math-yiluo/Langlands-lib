# Adelic points of the cocenter as rational points times images

`Langlands.Global.AdelicCocenterFactorizationStatement` is a Prop-valued definition. The module
states it and proves nothing.

## Statement

Let `F : Type` be a number field and `G`, `D` group schemes over `Spec F` with
`[IsAffine G.X.left]`, and `d : D ⟶ G` with `IsConnectedReductive G`, `IsDerivedSubgroup d` and
`IsSimplyConnected D`: $G$ is connected reductive and $d$ identifies the semisimple simply connected
group $D$ with the derived subgroup $G_{\mathrm{der}}$. Let `C` be a group scheme over `Spec F` with
`[IsAffine C.X.left]` and `IsTorus C`, and `q : G ⟶ C` with
`RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q`, so that $C = G/G_{\mathrm{der}}$ is the
cocenter. Then for every `y : AdelicGroupPoints F C` there is `b : AdelicGroupPoints F G` with

```text
y * (AdelicGroupPoints.map F G C q b)⁻¹ ∈ AdelicGroupPoints.rationalSubgroup F C
```

In words: $C(\mathbb A_F) = C(F)\cdot q(G(\mathbb A_F))$.

- `AdelicGroupPoints F G` (module `Langlands.Global.AdelicGroupPoints`) is the group
  $G(\mathbb A_F)$ of points with values in the adele ring of $F$.
- `AdelicGroupPoints.map F G C q` (module `Langlands.Global.AdelicGroupNormOneFunctorial`) is the
  continuous homomorphism $G(\mathbb A_F)\to C(\mathbb A_F)$ induced by $q$; it needs the two
  affineness instances.
- `AdelicGroupPoints.rationalSubgroup F C` is the image of $C(F)$ in $C(\mathbb A_F)$ under the
  diagonal embedding.

## Mathematical origin

The image $q(G(\mathbb A_F))$ is an open subgroup of $C(\mathbb A_F)$, because $q$ is smooth and
surjective with connected kernel. At every finite place $v$ the map $G(F_v)\to C(F_v)$ is onto by
Kneser's vanishing theorem $H^1(F_v,G_{\mathrm{der}})=1$
(`Langlands.Global.FiniteCocenterSurjectivityStatement`), and an open subgroup that contains the
finite-adelic image of all local points contains every point of $C$ with trivial archimedean
component. At the archimedean places the image of $G(F_\infty)$ is an open subgroup of
$C(F_\infty)$ and $C(F)$ is dense in $C(F_\infty)$ (`Langlands.Global.TorusInfiniteDensityStatement`),
so every coset of that open subgroup contains a rational point. Combining the two gives the
factorization. The Library carries out this combination, for a general open homomorphism to a
group over $F$, as `Langlands.Global.AdelicGroupPoints.exists_mul_map_inv_mem_rationalSubgroup`
(module `Langlands.Global.AdelicOpenImage`), and proves the case $F=\mathbb Q$ for tori as
`Langlands.Global.AdelicGroupPoints.exists_mul_map_inv_mem_rationalSubgroup_of_isTorus`
(module `Langlands.Global.AdelicTorusOpenImage`).

This is the arithmetic step in the proof of Theorem 6.6 of Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), printed pp. 383–384 (registered source
`kottwitz-1986-elliptic-singular-terms`), where Kneser's vanishing theorem is applied at the
finite places and the density of the rational points of the cocenter $D=G/G_{\mathrm{der}}$ at the
infinite place gives "Since D(Q) is dense in D(R), it maps onto D(R)/N_{C/R}D(C)". Kottwitz states
the argument in Galois cohomology; the statement here is its derived consequence for adelic points
of the cocenter.
