# The torus in the identity component of the Picard scheme of a nodal curve

The module `Langlands/AbelianScheme/NodalPicardTorusKernel.lean` identifies
the kernel of the normalization map `normalizationMap : P ⟶ ∏ⱼ J j` of
`Langlands/AbelianScheme/NodalPicardNormalizationMap.lean` with the split
torus `𝔾ₘʳ = splitTorus (Spec k) (ULift (Fin r))` carried by a
`NodalPicardData`: this is the exactness on the left of the normalization
sequence `1 → T → Pic⁰_{X/k} → ∏ᵢ Pic⁰_{X̃ᵢ/k}` of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2, Example 8 (printed
pp. 246–247, PDF pp. 253–254), with `T` split of rank `r`. The input is the
torus family `𝓛` of `NodalPicardKernelStatement`, recorded in the fields
`map_mul`, `map_baseChange`, `exists_eq`, `eq_one` of `NodalPicardData`. All
declarations are in the namespace `Langlands.AbelianScheme.NodalPicardData`.

## Declarations

- `torus`: the split torus `𝔾ₘʳ` over `Spec k`.
- `torusBundle z`: the pullback of `𝓛` along `X ×_k T ⟶ X ×_k 𝔾ₘʳ` for a point
  `z : T ⟶ 𝔾ₘʳ`; `torusBundle_comp`, `picardClass_torusBundle_mul`,
  `picardClass_torusBundle_naturality`.
- `torusToPicard : torus ⟶ Q`: the homomorphism whose value at `z` is the
  class of `torusBundle z` in the Picard scheme; `comp_torusToPicard`.
- `range_torusToPicard_subset`: its image lies in the image of `P`.
- `torusMap : torus ⟶ P`: the factorization through `P`; `torusMap_incl`,
  `comp_torusMap_incl`.
- `torusMap_comp_normalizationMap`: `torusMap` followed by the normalization
  map is trivial.
- `torusKernelHom T`, `torusKernelHom_injective`, `torusKernelHom_surjective`:
  on `T`-points, `torusMap` is an isomorphism onto the kernel of the
  normalization map on `T`-points.
- `torusKernelEquiv`, `torusKernelEquiv_kernelι`,
  `torusKernelEquiv_naturality`: the resulting natural group isomorphism from
  the points of the torus to the points of the kernel group scheme
  `GroupScheme.kernel (groupHom normalizationMap)`.
- `torusIsoKernel`: the isomorphism of group schemes
  `torus ≅ GroupScheme.kernel (groupHom normalizationMap)`.
- `torusIso`: the same isomorphism in `CommGroupScheme`,
  `splitTorus.commGroupScheme (Spec k) (ULift (Fin r)) ≅
  CommGroupScheme.kernel normalizationMap`.
- `smooth_kernel`: the kernel of the normalization map is smooth over `k`.

## Proofs

`torusToPicard` is `GroupScheme.homOfPoints` of `z ↦ picardClass e T
(torusBundle z)`, which is multiplicative by `map_mul` and `IsPicardMul`, and
natural by `picardClass_map`. The torus is connected
(`connectedSpace_splitTorus`), so the image of `torusToPicard` is connected
and contains the identity point; over a field the image of `P` is the
connected component of the identity point (`range_eq_connectedComponent`),
so `torusToPicard` factors through `P` by `IdentityComponent.liftHom`.

For a point `z` of the torus, `torusBundle z` has class `z ≫ torusMap ≫
incl`, so by `exists_degreeZeroClass_eq` the `j`-th component of the image of
`z` under the normalization map is the degree-zero class of the pullback of
`torusBundle z` to `Cⱼ ×_k T`, which is trivial by `map_baseChange`; hence
`torusMap_comp_normalizationMap` by `degreeZeroClass_one`.

Injectivity: if `z ≫ torusMap = 1`, the class of `torusBundle z` is `1`, so
`torusBundle z` comes from `T` (`picardClass_eq_one_iff`) and `z = 1` by
`eq_one`. Surjectivity: a point `y` of `P` in the kernel is the class of a line
bundle `L` on `X ×_k T` (`picardClass_surjective`); every component of the
normalization map at `y` is `1`, so the pullback of `L` to each `Cⱼ ×_k T`
comes from `T` (`exists_degreeZeroClass_eq`, `degreeZeroClass_eq_one_iff`),
and `exists_eq` writes `L = torusBundle z * pr_T^* M`; then `z ≫ torusMap` and
`y` have the same image in `Q`, and `incl` is a monomorphism.

The isomorphism of group schemes is `GroupScheme.isoOfPoints` applied to the
natural isomorphisms of points, using `kernelPointsEquiv` to describe points
of the kernel group scheme. Smoothness of the kernel follows from the
smoothness of the split torus (`smooth_splitTorus`) through this isomorphism
(`smooth_of_over_iso`).
