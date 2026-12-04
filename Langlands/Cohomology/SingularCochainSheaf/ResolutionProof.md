# The sheafified singular cochains resolve the constant sheaf: proof

`singularCochainSheafResolution` proves `SingularCochainSheafResolutionStatement`: on a strongly
locally contractible space `X`, the augmentation
`augmentation R M X : (constant sheaf of M)[0] ⟶ sheafComplex R M X` is a quasi-isomorphism. The
proof checks this at the points of `X` and then argues with germs. It is steps (i)–(ii) of
Petersen, *A remark on singular cohomology and sheaf cohomology* (arXiv:2102.06927v3), §1.4, with
the stalk condition verified by contractible neighborhoods.

## Reduction to fibers of presheaves

- `quasiIso_of_sheafFiber`: a morphism of cochain complexes of sheaves of modules on a
  topological space is a quasi-isomorphism if its images under the fiber functors at all points
  `Opens.pointGrothendieckTopology x` are. In each degree, the homology map is an isomorphism
  because these fiber functors jointly reflect isomorphisms
  (`Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology` and
  `IsConservativeFamilyOfPoints.jointlyReflectIsomorphisms` in Mathlib), and each fiber functor
  commutes with homology (`ShortComplex.homologyFunctorIso`).
- `presheafAugmentation R M X` is the augmentation of the presheaf complex `presheafComplex R M X`
  by the constant presheaf. `augmentation_eq` writes `augmentation R M X` as its degreewise
  sheafification, up to the isomorphism commuting sheafification with complexes concentrated in
  degree zero.
- `quasiIso_augmentation_of_presheafFiber`: sheafification followed by the fiber at `x` is the
  presheaf fiber at `x` (Mathlib's `presheafToSheafCompSheafFiberIso`). So it suffices that the
  presheaf fibers of `presheafAugmentation R M X` are quasi-isomorphisms. `fiberAugmentation`
  is this fiber, rewritten as a map from the fiber of the constant presheaf in degree zero
  (`presheafFiber_map_presheafAugmentation`).

## Germs

Elements of a presheaf fiber are germs `germ x U hx P z` of sections over open sets containing
`x` (Mathlib's `toPresheafFiber_jointly_surjective`). A germ vanishes exactly when the section
vanishes on a smaller open neighborhood (`germ_eq_zero`, from `toPresheafFiber_eq_iff'`). Germs
are compatible with restriction (`germ_restrict`) and with morphisms of presheaves
(`germ_naturality`).

`exists_contractible_cocycle` is the local step. Let `y` be a germ of a degree-`k` cochain whose
differential has zero germ. Then the differential of a representative vanishes on some open `W`
containing `x`. Strong local contractibility (`exists_contractible_nhds`) gives a contractible
neighborhood `N ⊆ W` of `x`, and `V`, the interior of `N`, contains `x`. The restriction of the
representative to the subspace `N` is a cocycle `w` of `complex R M N`, and the germ at `x` of
its restriction to `V` is `y`. The inclusions `V ⊆ N ⊆ W` are the maps `openIncl` and
`subsetIncl`, and their composite is the restriction of open sets (`res_openIncl_subsetIncl`).

## The fiber augmentation

`quasiIso_fiberAugmentation` uses `contractibleSingularCochain`, the proof of
`ContractibleSingularCochainStatement`, on the contractible subspace `N`:

- degree `0` (via `CochainComplex.quasiIsoAt₀_iff` and `ShortComplex.quasiIso_iff_of_zeros`): a
  germ of a `0`-cocycle comes from a cocycle `w` on `N`. Since `N` is contractible, `w` is a
  constant function `m`, so the germ is the image of the germ of `m` in the constant presheaf.
  The map is injective: if the germ of the constant `m` vanishes, then the constant cochain `m`
  vanishes on an open neighborhood `W` of `x`, and its value at the singular `0`-simplex at `x`
  shows `m = 0`;
- degree `n + 1` (via `quasiIsoAt_iff_exactAt`): a germ of an `(n + 1)`-cocycle comes from a
  cocycle `w` on `N`. Since the cochains of `N` are exact in positive degrees, `w = dψ`, and the
  germ of the restriction of `ψ` to `V` maps to the given germ under the differential.
