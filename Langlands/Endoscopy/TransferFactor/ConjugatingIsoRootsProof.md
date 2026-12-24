# Proof: transporting roots and coroots from the pinned torus

`Langlands.Endoscopy.TransferFactor.conjugatingIsoRoots` proves exactly
`Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsStatement.{u}`, imported
unchanged from `Langlands.Endoscopy.TransferFactor.ConjugatingIsoRoots`.

Fix the data of the statement: a group scheme $G$ over $F$, a separable closure
$K$ of $F$, pinning data `d` with pinned torus $\bar T$ and inclusion
$\bar\iota:\bar T\to G_K$, a torus $i:T\to G$, a point $h\in G(K)$, an
isomorphism $e:\bar T\simeq T_K$ with `IsConjugatingIso d i h e`, and a root
datum $P$ of $i_K$ in the sense of `IsRootDatumOf`. The hypotheses
`IsConnectedReductive G` and `IsMaximalTorus i` of the statement are not used:
connected reductivity of $G_K$ and maximality of the pinned torus come with
`d`, and maximality of $i_K$ is derived from them below.

## Implemented proof

**Agreement as morphisms.** Let $n$ be the base point of $G_K$ that
corresponds to $h$ under `basePoints F K G`, and let $\mathrm{Int}(n)$ be the
inner automorphism `innerIso n` of $G_K$. The theorem
`ConjugatingIsoRoots.square` proves
$$\mathrm{Int}(n) \circ \bar\iota = i_K \circ e$$
as morphisms of group schemes $\bar T \to G_K$. By `Grp.hom_ext` it suffices
to compare the underlying morphisms of schemes over $K$, and
`hom_ext_of_denseRationalPoints` reduces this to agreement on $K$-points,
given that $\bar T$ is reduced, $G_K$ is separated over $K$, and the
$K$-points of $\bar T$ are dense:

- $K$ is separably closed (`IsSepClosure.sep_closed`), hence infinite
  (`infinite_of_isSepClosed`);
- $\bar T$ is a split torus (`d.toSplitPinning.isSplitTorus`), hence integral
  (`IsSplitTorus.isIntegral`), hence reduced;
- density of $K$-points follows from
  `IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting`, applied with the
  finite Galois splitting `torusFiniteGaloisSplitting` over the infinite field
  $K$.

On a $K$-point $t$ of $\bar T$, `comp_innerIso_hom` writes the left side as
$n\,\bar\iota(t)\,n^{-1}$ (using `ConjugatingIsoRoots.constantPoint_self`: the
constant point of a base point at the identity test object is that base point).
After applying the injective group isomorphism `basePoints F K G`, this becomes
$h\,\bar\iota(t)\,h^{-1}$, which `IsConjugatingIso d i h e` identifies with
$i_K(e(t))$.

**Transport of the pinned root datum.** With this equality,
`IsRootDatumOf.torusTransport` shows that the pinned root datum transported
along $e$, `torusTransportRootDatum e d.toSplitPinning.rootDatum`, is a root
datum of $i_K$. Its roots are $\alpha_j \circ e^{-1}$ and its coroots are
$e \circ \alpha_j^\vee$; by definition these are `transportedRoot d e j` and
`d.toSplitPinning.rootDatum.coroot j ≫ e.hom`.

**Comparison with $P$.** The theorem `rootDatumUniqueness` (the proof of
`RootDatumUniquenessStatement`) is applied over $K$ to the connected reductive
group $G_K$ (`d.isConnectedReductive`) and $i_K$. Its two side conditions are:

- $T_K$ is split, by `IsSplitTorus.of_iso` along the group-scheme isomorphism
  underlying $e^{-1}$ (`ConjugatingIsoRoots.groupIso`);
- $i_K$ is a maximal torus: the pinned inclusion is maximal
  (`d.toSplitPinning.isMaximalTorus`), so is its composite with
  $\mathrm{Int}(n)$ (`IsMaximalTorus.comp_iso`), and so is its precomposite with
  $e^{-1}$ (`IsMaximalTorus.iso_comp`). By the equality above that composite
  is $i_K \circ e \circ e^{-1} = i_K$.

Uniqueness gives a bijection $f$ from the pinned root indices to those of $P$
with $P.\mathrm{root}\circ f$ and $P.\mathrm{coroot}\circ f$ equal to the
transported roots and coroots, which is the conclusion of the statement.

## Auxiliary declarations

- `ConjugatingIsoRoots.groupIso`: the isomorphism of underlying group schemes
  of an isomorphism of commutative group schemes.
- `ConjugatingIsoRoots.constantPoint_self`: `H.constantPoint g (Over.mk (𝟙 S)) = g`.
- `ConjugatingIsoRoots.square`: the equality of morphisms described above.

## Dependencies and provenance

The module imports the unchanged statement module and the proved interfaces
`Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt`,
`Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeDensity`,
`Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof`,
`Langlands.GroupScheme.Torus.Integral`,
`Langlands.GroupScheme.Torus.MaximalTransport`,
`Langlands.GroupScheme.Reductive.RootDatumTorusTransport`,
`Langlands.GroupScheme.Reductive.RootDatumUniquenessProof` and
`Langlands.GroupScheme.Reductive.LocalSplitNegSimple`.

The mathematical source is recorded in the statement Markdown: Langlands and
Shelstad, *On the definition of transfer factors* (1987), §2.3. The proof
follows the route sketched there: agreement on points determines the maps from
the split torus over the infinite field $K$, and the root datum of a maximal
torus is unique up to reindexing, so the transported pinned roots and coroots
are those of $P$.
