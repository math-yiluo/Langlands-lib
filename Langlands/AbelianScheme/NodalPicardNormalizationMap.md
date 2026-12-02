# The normalization map on the identity component of the Picard scheme

The module `Langlands/AbelianScheme/NodalPicardNormalizationMap.lean` builds
the homomorphism `π^* : Pic⁰_{X/k} ⟶ ∏ⱼ Pic⁰_{Cⱼ/k}` of the normalization
sequence of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered
as `bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2, Example 8 (printed
pp. 246–247, PDF pp. 253–254), for a curve `p : X ⟶ Spec k` over a field with
a `NodalNormalization` `D` (components `Cⱼ` with structure morphisms `c j` and
normalization morphisms `ν j : Cⱼ ⟶ X`). In BLR the map is the pullback of
line bundles along the normalization `π : X̃ = ⨆ X̃ᵢ ⟶ X`; here it is
constructed on points from a universal line bundle and assembled with the
Library's `GroupScheme.homOfPoints`.

## The structure `NodalPicardData`

`NodalPicardData p` bundles the data used by this module and by
`NodalPicardTorusKernel` and `NodalPicardLocalSections`:

- a commutative group scheme `Q` over `Spec k` with a representation
  `e : (picardFunctor p).obj.RepresentableBy Q.X` and `he : IsPicardMul p e`
  (the Picard scheme);
- a commutative group scheme `P` with `i : P ⟶ Q` and
  `hi : IsRelativeIdentityComponent Q.toGrp (groupHom i)` (the identity
  component `Pic⁰_{X/k}`);
- `D : NodalNormalization p`;
- a rational point `σ` of `X` (`hσ : σ ≫ p = 𝟙`) and the condition
  `hf : 𝒪_T ≅ p_{T,*} 𝒪_{X_T}` for every `T` over `k`;
- rational points `σC j` of the components and the same condition `hc j` for
  each `c j`;
- abelian schemes `J j` with representations `rJ j` of the degree-zero Picard
  functor `picardFunctorDegree (D.c j) 0` and `hrJ j : IsPicardZeroMul (D.c j)
  (rJ j)` (the Jacobians of the components);
- a rank `r` and a line bundle `𝓛` on `X ×_k 𝔾ₘʳ`, where
  `𝔾ₘʳ = splitTorus (Spec k) (ULift (Fin r))`, with the four properties
  `map_mul`, `map_baseChange`, `exists_eq`, `eq_one` of
  `NodalPicardKernelStatement` (the torus family).

The proof of `SemistablePicardZeroSemiabelianReductionStatement` produces
these data from the hypotheses of `SemistablePicardZeroSemiabelianStatement`.

The map `NodalNormalization.baseChange` preserves the projection to `T` by
`NodalNormalization.baseChange_snd` and commutes with base change in `T` by
`baseChangeMap_comp_baseChange`. The corresponding line-bundle identities are
`pic_map_baseChange_snd` and `pic_map_baseChange_baseChangeMap`. The module
also registers the component instances for smoothness of relative dimension
one, properness, geometric connectedness and smoothness.

## Declarations in `NodalPicardData`

- `incl`: the inclusion `P ⟶ Q` as a morphism over `k`.
- `universalBundle`: a line bundle on `X ×_k P` whose class
  (`picardClass`, from `Langlands.AbelianScheme.PicardClassMap`) is `incl`;
  `picardClass_universalBundle`, `picardClass_map_universalBundle`.
- `exists_eq_universalBundle`: a line bundle `L` on `X ×_k T` whose class is
  `y ≫ incl` for a point `y : T ⟶ P` is `y^*(universalBundle) * pr_T^* N` for a
  line bundle `N` on `T`.
- `picardPresheafDegree_map_snd`, `picardPresheafDegree_universalBundle`: line
  bundles pulled back from `T` have fibrewise degree zero on `Cⱼ ×_k T`, and
  the pullback of `universalBundle` to `Cⱼ ×_k P` has fibrewise degree zero.
- `universalBundleDegreeZero j`: that pullback, as a section of
  `picardSubfunctorDegree (D.c j) 0` over `P`.
- `φ j : P ⟶ J j`: its class (`degreeZeroClass`).
- `degreeZeroClass_mul_map_snd`: twisting by a line bundle from `T` does not
  change a degree-zero class.
- `exists_degreeZeroClass_eq`: if `L` on `X ×_k T` has class `y ≫ incl`, then
  the pullback of `L` to `Cⱼ ×_k T` has fibrewise degree zero and its class in
  `J j` is `y ≫ φ j`.
- `mul_comp_φ`, `φ_naturality`: `y ↦ y ≫ φ j` is multiplicative and natural in
  `T`.
- `φHom j : P ⟶ J j`: the homomorphism of group schemes with these points;
  `comp_φHom`.
- `jacobian`: the product abelian scheme `AbelianScheme.pi` of the `J j`
  (indexed by `ULift (Fin D.numComponents)`); `jacobianπ j` its projections;
  `jacobian_ext` (points are determined by their components) and
  `one_comp_jacobianπ`.
- `normalizationMap : P ⟶ jacobian` in `CommGroupScheme`, the product of the
  `φHom j`; `comp_normalizationMap_π` computes its components.

## Proofs

`universalBundle` exists by `picardClass_surjective` (using `σ` and `hf`), and
`exists_eq_universalBundle` is `picardClass_eq_iff`.

The fibrewise degree of the pullback of `universalBundle` to `Cⱼ ×_k P` is
locally constant on `P` (the package's
`isLocallyConstant_picardPresheafDegree`), and `P` is connected
(`connectedSpace_of_isRelativeIdentityComponent`), so it suffices to compute
it at the identity point. There the class of the pullback of
`universalBundle` along the unit `η : Spec k ⟶ P` is `η ≫ incl = 1`, so by
`picardClass_eq_one_iff` this pullback comes from the base, and its pullback
to `Cⱼ` comes from the base as well; line bundles from the base have degree
zero (`picardPresheafDegree_mul_map_snd` applied to the trivial bundle).

For `exists_degreeZeroClass_eq`, write `L = y^*(universalBundle) * pr_T^* N`;
its pullback to `Cⱼ ×_k T` is the base change along `y` of
`universalBundleDegreeZero j` times a line bundle from `T`, so it has
fibrewise degree zero, and its class is `y ≫ φ j` by `degreeZeroClass_map` and
`degreeZeroClass_mul_map_snd` (whose proof uses the package's exactness
theorem `range_pic_mapHom_snd_eq_ker_toPicardFunctorHom` for `c j` and
`hc j`). Applying it to `y`, `y'` and `y * y'` with the product of the two
pulled-back universal bundles, and using `IsPicardMul` and `IsPicardZeroMul`,
gives `mul_comp_φ`. The homomorphism `φHom j` is then
`GroupScheme.homOfPoints`, and `normalizationMap` is `Limits.Pi.lift` of the
`φHom j` into the product group scheme.
