# The extension-of-scalars map on ordinary cohomology, computed by a resolution

The module `Langlands.Cohomology.CompactScalarExtensionMap` gives an explicit `L`-linear
isomorphism `L ⊗[K] Hⁿ(X, F_K) ≃ Hⁿ(Γ(X, Ω))`. Here `K → L` is a field extension, `X` is a
compact Hausdorff space, `F_K` is a sheaf of `K`-modules, and `Ω` is a resolution of a sheaf
`F_L` of `L`-modules by sheaves acyclic for ordinary cohomology. The Library theorem
`CompactScalarExtension.nonempty_baseChange_linearEquiv` only asserts that some isomorphism
`L ⊗[K] Hⁿ(X, F_K) ≃ Hⁿ(X, F_L)` exists. This module names the map, shows that it is induced by
`φ : F_K ⟶ F_L`, and lets any acyclic resolution of `F_L`, for example a de Rham complex,
compute the target. All declarations are in the namespace
`Langlands.Cohomology.CompactScalarExtensionMap`.

Notation as in `Langlands.Cohomology.CompactScalarExtension`. `res X K L` is restriction of
scalars from sheaves of `L`-modules to sheaves of `K`-modules, and `Γ X R` is the global
sections functor `CompactDirectSum.Γ`, whose right derived functors are ordinary cohomology.
`smulEnd F z` is multiplication by `z ∈ L` on a sheaf `F` of `L`-modules.

## The map

Fix `φ : F_K ⟶ res F_L`, an `L`-module `M` and a `K`-linear map
`ρ : Hⁿ(X, res F_L) ⟶ M`, where `M` is regarded as a `K`-module by restriction of scalars.

- `cohomologyToModule φ n ρ` is the composite `Hⁿ(X, F_K) → Hⁿ(X, res F_L) → M` of the map
  induced by `φ` and `ρ`.
- `baseChangeMap φ n ρ : L ⊗[K] Hⁿ(X, F_K) →ₗ[L] M` is its `L`-linear extension
  (`LinearMap.liftBaseChange`). On pure tensors it is `l ⊗ x ↦ l • ρ(φ_* x)`
  (`baseChangeMap_tmul`).
- `bijective_baseChangeMap`: let `X` be compact Hausdorff and `ρ` an isomorphism. Assume `ρ`
  turns the map induced by `smulEnd F_L z` into multiplication by `z` on `M`, for every
  `z ∈ L` (hypothesis `hρ`). Let `b` be a basis of `L` over `K` indexed by `B`, and `e` an
  isomorphism from the sheaf `LocallyFiniteSum.sheaf B F_K` of locally finite `B`-families of
  sections of `F_K` to `res F_L`. Assume `e` sends the family supported at `i` to `b i • φ`
  (hypothesis `he`, as in `nonempty_baseChange_linearEquiv`). Then `baseChangeMap φ n ρ` is
  bijective.

The proof is the argument of `nonempty_baseChange_linearEquiv`, written for an abstract `ρ`.
The basis identifies `B →₀ Hⁿ(X, F_K)` with `L ⊗[K] Hⁿ(X, F_K)`
(`TensorProduct.finsuppScalarLeft` and `b.repr`). Under this identification the map becomes,
on the summand of `i`, the map induced by `φ` followed by multiplication by `b i`. By `hρ` and
`he` this is `ρ` composed with the map induced by `e` and the inclusion of the `i`-th summand.
These assemble to a bijection by `CompactDirectSum.lsum_cohomology_bijective`.

## Computing with an acyclic resolution

- `res_preservesHomology`: restriction of scalars preserves homology, because it preserves
  exactness of short complexes of sheaves (`RestrictScalarsSheaf.map_exact`).
- `isZero_rightDerived_res`: on a compact Hausdorff space, if a sheaf `G` of `L`-modules has
  zero ordinary cohomology in degree `n + 1` over `L`, then `res G` has zero ordinary cohomology
  in degree `n + 1` over `K`. The Library isomorphism `CompactScalarExtension.rho` identifies
  the latter with the restriction of scalars of the former.

Now let `ε : F_L[0] ⟶ Ω` be a quasi-isomorphism of complexes of sheaves of `L`-modules. Let
`hΩ` say that every term `Ω.X i` has zero ordinary cohomology in every positive degree.

- `resAug ε` is the restriction of scalars of `ε`, `AcyclicResolution.mapResolutionAugmentation`
  for `res X K L`. It is again a quasi-isomorphism (`quasiIso_resAug`).
- `sectionsComplex Ω` is the complex of `L`-modules of global sections of `Ω`.
- `isIso_resolutionComparison_resAug`: under `hΩ`, the comparison map
  `AcyclicResolution.resolutionComparison` of `resAug ε` for `Γ X K` is an isomorphism in every
  degree. This is `ExactBaseChange.isIso_resolutionComparison_of_acyclic` with
  `isZero_rightDerived_res`.
- `resRho ε hΩ n : Hⁿ(X, res F_L) ⟶ Hⁿ(sectionsComplex Ω)` is the inverse of that comparison
  followed by the identification of the homology of the restricted complex with the restriction
  of scalars of the homology (`ShortComplex.mapHomologyIso`). It is an isomorphism
  (`isIso_resRho`).
- `smulChain' Ω z` is multiplication by `z` on `Ω`, and `ε_smulChain` says that `ε` commutes
  with multiplication by `z`. `resRho_smul` is hypothesis `hρ` for `resRho`. Multiplication by
  `z` on `res F_L` lies over multiplication by `z` on `res Ω`
  (`AcyclicResolution.mapResolutionAugmentation_naturality`). The comparison maps are natural
  (`AcyclicResolution.resolutionComparison_naturality`), and on the global sections of `Ω` the
  multiplication is `z • 𝟙`. The proof is that of `CompactScalarExtension.rho_smul`, with the
  injective resolution replaced by `Ω`.
- `bijective_baseChangeMap_resRho ε hΩ φ n b e he`: with `b`, `e`, `he` as above,
  `baseChangeMap φ n (resRho ε hΩ n)` is bijective.
- `baseChangeEquiv ε hΩ φ n b e he : L ⊗[K] Hⁿ(X, F_K) ≃ₗ[L] Hⁿ(sectionsComplex Ω)` is the
  resulting isomorphism, equal to `baseChangeMap φ n (resRho ε hΩ n)`
  (`baseChangeEquiv_apply`).

## Provenance

This is an internal refinement of `CompactScalarExtension.nonempty_baseChange_linearEquiv`. It
follows that proof, with the abstract isomorphism `ρ` in place of the comparison with an
injective resolution. The resolution version makes the isomorphism computable by any resolution
of `F_L` by acyclic sheaves, such as a de Rham complex of `c`-soft sheaves of smooth forms
resolving a sheaf of locally constant functions. The module does not prove that the map is
natural for morphisms of sheaves or for maps of spaces.
