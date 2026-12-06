# Push-outs along Steinberg symbols of bounded exponent

The module `Langlands.Covering.BrylinskiDeligne.SymbolSplitCover` sets up the
push-out of a cover of a split reductive group by \(\mathbf K_2\) along a
Steinberg symbol of bounded exponent. The modules
`SymbolSplitCoverUniqueness`, `SymbolSplitCoverAlgebra`,
`SymbolSplitCoverSigma`, `SymbolSplitCoverLocal` and
`SymbolSplitCoverTopology` build on it. They prove that the push-out carries
exactly one cover topology in the sense of
`ArchimedeanSplitCover.IsCoverTopology`
(`SymbolSplitCover.existsUnique_isCoverTopology`).

## Symbols of bounded exponent

`ExponentSymbol F A n`, for a field \(F\) with a topology, a commutative group
\(A\) and a natural number \(n\), bundles

- a Steinberg symbol \(s\) = `symbol : SteinbergSymbol F A`;
- `pow_eq_one`: \(a^n=1\) for every \(a\in A\);
- `natCast_ne_zero`: \(n\neq0\) in \(F\);
- `isOpen_range_pow`: the \(n\)-th powers form an open subset of
  \(F^\times\).

`ExponentSymbol.symbol_pow_right`: \(s(a,z^n)=s(a,z)^n=1\).

These conditions hold, for example, for the \(n\)-th Hilbert symbol of a
nonarchimedean local field containing a primitive \(n\)-th root of unity,
with values in \(\mu_n(F)\). Over
\(\mathbb R\) or \(\mathbb C\), every Steinberg symbol with values in a
finite group \(A\) does, with \(n=|A|\)
(`ArchimedeanSplitCover.exponentSymbolOfFinite`, using
`ArchimedeanCoverPowers.isOpen_range_powMonoidHom`).

## The cover of a split torus

Namespace `Langlands.Covering.BrylinskiDeligne.SymbolTorusCover`, for a split
torus \(T\) over \(F\) (`hT : IsSplitTorus T.toGrp`) and a bisector \(D\) of a
quadratic form on its cocharacter lattice.

- `Cover sym hT D`: the extension `TorusSymbol.Extension hT D.form s` of
  \(T(F)\) by \(A\): pairs \((a,t)\in A\times T(F)\) with the multiplication
  twisted by the tensor symbol of \(D\) and \(s\).
  `groupExtension sym hT D` is the exact sequence
  \(1\to A\to\) `Cover` \(\to T(F)\to1\) (`groupExtension_inl`,
  `groupExtension_rightHom`), and `sectionMap sym hT D` is the distinguished
  section \(t\mapsto(1,t)\) (`sectionMap_apply`, `rightHom_sectionMap`,
  `sectionMap_one`).
- `fromK2 sym hT D`: the homomorphism from the cover of \(T(F)\) by
  \(\mathbf K_2(F)\) (`TorusK2Cover.Extension`), the push-out map
  `TorusK2Cover.pushoutMap` of the symbol. It is `MilnorK2.lift` of \(s\) on
  the kernels (`fromK2_inl`), the identity on \(T(F)\) (`rightHom_fromK2`),
  and preserves the distinguished sections (`fromK2_sectionMap`).
- `eq_inl_mul_sectionMap`: every element \(y\) is \(a\cdot(1,\bar y)\) for
  some \(a\in A\), where \(\bar y\) is its image in \(T(F)\).
- `sectionMap_mul_of_mem_left`, `sectionMap_mul_of_mem_right`: the
  distinguished section is multiplicative on \(ut\) and on \(tu\) when \(u\)
  lies in the subgroup `TorusSymbol.powerSubgroup T n` of \(n\)-th powers.
  The twisting cocycle is a product of values of \(s\) with one argument an
  \(n\)-th power, hence trivial
  (`TorusSymbol.symbol_eq_one_of_mem_powerSubgroup_left`, `..._right`).

Topology, for a topological ring \(F\), \(T(F)\) with
`rationalPointTopology` and \(A\) discrete:

- `isOpen_powerSubgroup`: the \(n\)-th powers form an open subgroup of
  \(T(F)\) (`ArchimedeanCoverPowers.isOpen_powerSubgroup` with
  `isOpen_range_pow`).
- `isTopologicalGroup`: with the product topology of \(A\times T(F)\)
  (`NormalizedTwoCocycle.Extension.instTopologicalSpace`), the cover is a
  topological group. This is `TorusSymbol.isTopologicalGroup_extension`: the
  cocycle is constant on the cosets of an open subgroup.
- `continuous_rightHom`, `continuous_sectionMap`: the projection and the
  distinguished section are continuous.
- `isHomeomorphicTrivialFiberBundle`, `isLocalHomeomorph_rightHom`: the
  projection is homeomorphic to the projection \(T(F)\times A\to T(F)\), so
  it is a covering map and a local homeomorphism. The private lemma
  `isCoveringMap_of_isHomeomorphicTrivialFiberBundle` (a map homeomorphic to
  the projection of a product with a discrete fibre is a covering map) is a
  copy of the private lemma of the same name in
  `Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTopology`.

## The cover of \(G(F)\)

Namespace `Langlands.Covering.BrylinskiDeligne.SymbolSplitCover`. Let \(G\) be
a split reductive group over \(F\) with split pinning `p`, simply connected
derived cover with pinning `q`, Chevalley model `M`, bisector datum \(\delta\),
and let `S : SteinbergTorusCover q M δ E` be a cover of \(G(F)\) by
\(\mathbf K_2(F)\).

- `Cover sym S`: the push-out `SplitK2CoverPushout.Cover S s` of \(S\) along
  the symbol, with the exact sequence `extension sym S`:
  \(1\to A\to\) `Cover sym S` \(\to G(F)\to1\). The image of \(A\) is central
  (`central`).
- `rootLift sym S α t` \(=\tilde x_\alpha(t)\): the lift of the root point
  \(x_\alpha(t)\) (`rightHom_rootLift`).
- `torusLift sym S`: the injective homomorphism from the cover
  `SymbolTorusCover.Cover sym p.isSplitTorus δ.bisector` of \(T(F)\), over
  the map \(T(F)\to G(F)\) (`rightHom_torusLift`, `torusLift_injective`).
- `unipotentSplitting sym S hinj`: the splitting of the cover over the
  unipotent subgroup \(U_\Psi(F)\) generated by the root points of a set
  \(\Psi\) of roots, given the injectivity of the Steinberg group on the
  corresponding subgroup. `eq_unipotentSplitting`: every homomorphism
  \(U_\Psi(F)\to\) `Cover sym S` over the inclusion is this splitting. This
  uses `natCast_ne_zero` and `pow_eq_one` through
  `SplitK2CoverPushout.eq_unipotentSplitting`.
- `IsCoverTopology sym S`: the predicate
  `ArchimedeanSplitCover.IsCoverTopology s S` for a topology on the push-out:
  a group topology for which the projection to \(G(F)\) is a local
  homeomorphism, the root lifts are continuous and the map from the torus
  cover, with its product topology, is continuous.

All declarations of the cover of \(G(F)\) are abbreviations of, or restate,
declarations of `SplitK2CoverPushout` for the symbol \(s\).

## Origin

Brylinski and Deligne (*Central extensions of reductive groups by
\(\mathbf K_2\)*, Publ. Math. IHÉS 94 (2001), §10.1, Lemma 10.2 and
Construction 10.3, printed pp. 69–70) push the extension of \(G(F)\) by
\(\mathbf K_2(F)\), for a local field \(F\), out along the universal locally
constant symbol \(\mathbf K_2(F)\to\mathbf K_2^{\mathrm{cont}}(F)\), and
topologize the result through the multiplicative \(\mathbf K_2\)-torsor of
the extension. The modules built on this one construct a topology on the
push-out along any symbol satisfying the conditions of `ExponentSymbol` from
the presentation of the cover instead. These conditions are what this
construction uses of the symbol: it is trivial when one argument is an
\(n\)-th power, and the \(n\)-th powers form an open subgroup of
\(F^\times\), so the values of the symbol that occur near the identity are
trivial.
