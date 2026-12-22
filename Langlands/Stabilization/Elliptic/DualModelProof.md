# Existence of a matrix L-group with coherent dual torus embeddings

`Langlands.Stabilization.Elliptic.dualModelStatement` proves
[`DualModelStatement`](DualModel.md). For a connected reductive group $G$ over a number
field $F$, it takes the fixed choice `chosenChoice F G hG` of a maximal torus $T_0$ and
builds the L-group and the embeddings from the pinned dual group of $(G_{\bar F},T_{0,\bar F})$
(`dualModelOfChoice`). Write $\Gamma=\operatorname{Gal}(\bar F/F)$.

The construction is the standard one for the Galois form of the L-group (Borel,
*Automorphic L-functions*, Proc. Sympos. Pure Math. 33 (1979), part 2, §2). It is carried out
in explicit matrix coordinates. The helper modules are in `Langlands/Stabilization/Elliptic/DualModel/`, each with its
own page.

## The L-group

The complex dual group $\widehat G$ of the based root datum of $(G_{\bar F},T_{0,\bar F})$ is
realized as a Chevalley group with a closed matrix embedding
([`Chevalley`](DualModel/Chevalley.md)). $\Gamma$ acts on the based root datum by the star
action, which factors through a finite group $Q$. The representation induced from the pinned
action of $Q$ realizes $\widehat G\rtimes Q$ by block diagonal matrices and block permutation
matrices ([`Induced`](DualModel/Induced.md)). The L-group is the group of pairs $(g,\sigma)$
with $g$ in the coset of $\widehat G$ over the image of $\sigma$ in $Q$
([`LGroup`](DualModel/LGroup.md)). Its fields in `DualModel`:

- `closed` and `section_exists`: the star action is trivial on an open subgroup of $\Gamma$
  (`exists_open_le_ker_star`), and the kernel of $\Gamma\to Q$ is the kernel of the star action
  (`MonoidHom.ker_rangeRestrict`). So `lgroup_closed` and `lgroup_section` apply.
- `algebraic`: the image of a closed embedding is cut out by polynomial equations in the
  entries ([`Closed`](DualModel/Closed.md), [`Zariski`](DualModel/Zariski.md)).
- `reductive`: representations of the reductive group $\widehat G$ are completely
  reducible. By Kolchin's theorem a normal subgroup of unipotent matrices is then trivial
  ([`Reductive`](DualModel/Reductive.md), [`Unipotent`](DualModel/Unipotent.md)).
- connectedness of the dual group, required by `MatrixLGroup`, comes from connectedness of
  the complex points of a smooth connected group ([`Connected`](DualModel/Connected.md)).

## The embeddings

For each choice $a$ the Galois pinnings at $T_0$ and $T_a$ are related by a geometric
conjugation which intertwines the star actions
(`StarActionIndependence.starActionIndependence`). The embedding of the dual torus of $T_a$
is the diagonal dual torus of $\widehat G$ transported along this conjugation
([`Embeddings`](DualModel/Embeddings.md)). The clauses of `IsDualEmbedding` use:

- the diagonal form and self-centralizing property of the dual torus
  ([`Normalizer`](DualModel/Normalizer.md));
- the identification of dual roots with coroots: root groups of $\widehat G$ give the
  polynomial one-parameter subgroups ([`RootGroups`](DualModel/RootGroups.md)), and
  conversely the tangent vector of such a subgroup is a root vector
  ([`Curves`](DualModel/Curves.md), [`Tangent`](DualModel/Tangent.md),
  [`DualRoots`](DualModel/DualRoots.md));
- for the Galois clause, the Galois action on the root datum of $T_a$ is the star action
  corrected by a Weyl element. That Weyl element is realized in $\widehat G$, and the star
  action is realized by the block permutations.

The root datum in the coroot clause is the one in the Galois pinning datum of $T_a$, with its
`IsRootDatumOf` and reducedness fields.

## The comparison

`compare` is `embed_compare` ([`Compare`](DualModel/Compare.md)). Geometric conjugation from
$T_a$ to $T_b$ through $e$, transported back to $T_0$, is a normalizing point of $T_0$. By the
Weyl group statement this is a Weyl element with prescribed coweight map. On the dual side,
conjugation of the two embeddings in $\widehat G$ is a Weyl element of the dual normalizer
with the corresponding coweight map. The two lattice automorphisms agree.
