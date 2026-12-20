# The rational standard Levi on the full torus

`Langlands.Endoscopy.Weighted.diagramStandardLevi` proves
[`DiagramStandardLeviStatement`](DiagramStandardLevi.md). The construction
explains the passage from the standard dual Levi in (1) to the corresponding
standard Levi over $F$ in Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.2, pp. 149–150 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The input here is already a fixed dominant cocharacter on the original
side. The argument applies over any characteristic-zero field $F$ with
algebraic closure $K$.

## Descent and the group over the ground field

Write $i:T\to G$ for the given torus inclusion. Since $T_K$ splits, $T$
is a torus and hence affine. The extension $K/F$ is Galois. The rational
chamber hypothesis identifies the star action with the ordinary action on
the root datum. Its coweight map at $\sigma^{-1}$ acts on $X_*(T_K)$ by
$\sigma$, because this map is contravariant. Thus `descend` obtains
ordinary Galois invariance of $\nu$. The cocharacter part of
[`galoisInvariantLattices`](../../GroupScheme/Torus/GaloisInvariantLatticesProof.md)
gives $\mu:\mathbb G_m\to T$ over $F$ whose base change is $\nu$.

Take the closed inclusion $j:M\to G$ given by
`Dynamic.Affine.centralizerHom` for $i\circ\mu$. It represents the
centralizer on all test schemes. Factor $i\circ\mu$ through its split
subtorus image $A$ by a schematically dominant map. The equality
`dynamicCentralizer_eq_torusCentralizer_image` shows that $j$ also
represents $Z_G(A)$. This allows $\mu$ to be nonprimitive or zero.

## The common torus and its zero roots

In `realize`, commutativity of $T$ gives a factorization $i=j\circ t$
with $t:T\to M$. Base change carries $j$ to a closed representative of
$Z_{G_K}(i_K\circ\nu)$. By `dynamicCentralizerReductive`, $M_K$ is
connected reductive. The composite $j_K\circ t_K$ is the original
maximal torus, so `IsMaximalTorus.of_comp` gives maximality of $t_K$
in $M_K$. Choose a reduced root datum for it by `rootDatumExistence`.

The lemma `zero_base` uses `relativeRoots_centralizer_factor` with
`dynamicLie` to identify the roots of $M_K$ with

$$
\{\alpha\in\Phi(G_K,T_K)\mid \langle\alpha,\nu\rangle=0\}.
$$

[`IsRootDatumOf.coweightSubgroupRootEmbedding`](../../GroupScheme/Rational/CoweightSubgroupCoroots.md)
provides an embedding of root indices matching the integral coroots as
well as the roots. `root_range_eq_coweight_zero` and `range_index_eq`
identify its image exactly. Dominance gives the sign of each root with
nonzero pairing, by `isPos_iff_root'_pos_of_simple_nonneg`. These facts
supply a [`FaceDatum`](../../LinearAlgebra/RootDatumZeroFace.md) with
identity weight and coweight maps. Its base has precisely the inherited
simple roots on the zero face. `RootPinning.ofSplitMaximalTorus` chooses
simple root vectors over $K$ for that base.

## Chamber and lattice maps

Both lattices are those of $T_K$, so the pullback and pushforward are
identity equivalences. The two pairings are the canonical lattice
pairing. The equation $j_K\circ t_K=i_K$ verifies `IsLeviTorusMap` on
every geometric cocharacter, including central directions.

The ordinary character actions agree because the torus over $F$ is the
same. In `restrict_chamber`, injectivity of the ambient root map and the
character identification then show that the index embedding intertwines
the ordinary actions. The ambient action preserves the simple roots, so
it also preserves the inherited base. `starAction_eq_galoisAction` gives
the rational chamber for $M$ and hence compatibility with the star actions
on the entire character lattice. No descent of the root vectors is needed.
