# The cover topology of the \(n\)-fold cover

The module `Langlands.Covering.BrylinskiDeligne.LocalSplitCoverTopology`
proves `CoverTopologyStatement` of
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`, as the theorem
`coverTopologyStatement`. Let \(F\) be a nonarchimedean local field
containing a primitive \(n\)-th root of unity, and let `S` be a cover of
\(G(F)\) by \(K_2(F)\) with the structure of a `SteinbergTorusCover`. Then
the push-out `Cover hζ S` of `S` along the \(n\)-th Hilbert symbol carries
exactly one topology satisfying `IsCoverTopology hζ S`. Such a topology
makes the cover a topological group whose projection to \(G(F)\) is a local
homeomorphism, and makes the root lifts and the map from the \(n\)-fold
cover of \(T(F)\) continuous. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`. The checked
declaration uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

Uniqueness is `isCoverTopology_unique` of `LocalSplitCoverUniqueness`. For
existence, \(\sigma=\) `sigma hζ S` is the big-cell section of
`LocalSplitCoverSigma`.

- `exists_openSubgroup_sigma_mul`: there is an open subgroup \(K\) of
  \(G(F)\), contained in the big cell, with
  \(\sigma(gg')=\sigma(g)\sigma(g')\) for \(g,g'\in K\). By
  `eventually_sigma_mul` there is a neighbourhood \(W\) of \(1\) with this
  property on \(W\times W\) (`Filter.eventually_prod_self_iff`). The group
  \(G(F)\) is locally profinite
  (`Langlands.BruhatTits.rationalPoint_isLocallyProfinite`, using that \(G\)
  is smooth and affine). So van Dantzig's theorem
  (`Langlands.Topology.LocallyProfiniteProof.vanDantzig`) gives a compact
  open subgroup \(K\subseteq W\cap\Omega\), where \(\Omega\) is the big cell,
  a neighbourhood of \(1\) (`bigCell_mem_nhds`).
- `localSplitData hζ S K hKΩ hK`: the data of
  `Langlands.KazhdanPatterson.LocalSplitData` for the projection of the cover:
  the open subgroup \(K\), the homomorphism \(k\mapsto\sigma(k)\) on \(K\),
  which lies over the inclusion (`rightHom_sigma`), and local conjugation.
  For every \(x\) in the cover and all \(u\in K\) near \(1\),
  \(x\sigma(u)x^{-1}=\sigma(\bar xu\bar x^{-1})\) with \(\bar xu\bar x^{-1}\in K\).
  This holds because every element of the cover is good (`isGood`) and
  conjugation in \(G(F)\) is continuous (`tendsto_conj_one`).
- `exists_isCoverTopology`: the topology `LocalSplitData.topology` of this
  local splitting is a cover topology.
  1. It is a group topology (`LocalSplitData.isTopologicalGroup`), and the
     projection is a local homeomorphism
     (`LocalSplitData.isLocalHomeomorph_projection`).
  2. \(\sigma\) tends to \(1\) at \(1\). The neighbourhoods of \(1\) in the
     cover are the images under \(\sigma\) of the neighbourhoods of \(1\) in
     \(K\) (`LocalSplitData.nhds_one_eq_map_lift`), and \(K\) is open.
  3. The root lifts are continuous. \(\tilde x_\alpha=\sigma\circ x_\alpha\)
     exactly (`sigma_rootPoint`), and \(x_\alpha\) is continuous
     (`continuous_rootPoint`), so \(\tilde x_\alpha\) is continuous at \(0\).
     It is additive (`rootLift_add`), hence continuous everywhere.
  4. The map from the torus cover is continuous. It is a homomorphism of
     topological groups (`LocalTorusCover.isTopologicalGroup`), so continuity
     at \(1\) suffices (`continuous_of_continuousAt_one`). Near \(1\) every
     element \(y\) of the torus cover equals the distinguished section of its
     image \(\bar y\in T(F)\) (`eventually_eq_section`, with
     `LocalTorusCover.isLocalHomeomorph_rightHom` and
     `LocalTorusCover.continuous_sectionMap`). So near \(1\) the map is
     \(y\mapsto\sigma(\bar y)\) (`sigma_torusMap`), which tends to \(1\) by
     step 2 and `continuous_torusMap`.
- `coverTopologyStatement`: combine `exists_isCoverTopology` and
  `isCoverTopology_unique`.

## Relation to the literature

Brylinski and Deligne, *Central extensions of reductive groups by
\(\mathbf K_2\)*, Publ. Math. IHÉS 94 (2001), §10.1 and Construction 10.3
(printed p. 69, PDF p. 65), use the universal locally constant symbol to
push out a multiplicative \(\mathbf K_2\)-torsor to a topological central
extension by the full group \(\mu(F)\) of roots of unity of \(F\).
Gan and Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §3.1 (printed p. 204,
PDF p. 222), form the degree-\(n\) push-out along the
\(\lvert\mu(F)\rvert/n\)-th power of that symbol.

The Lean proof constructs the topology on the norm-residue push-out
`Cover hζ S` from its Steinberg and torus presentation. It uses a homomorphic
lift on an open subgroup and local preservation by conjugation, the
construction of Kazhdan and Patterson, *Metaplectic forms*, §0.1
(printed p. 43, PDF p. 10), as formalized in
`Langlands.Covering.KazhdanPatterson.LocalSplitTopology`.
