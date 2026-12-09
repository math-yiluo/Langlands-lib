# Embedding a module on projective space into copies of a twist: the proof

The module `Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistEmbeddingProof` proves

```lean
theorem Langlands.Cohomology.ArtinComparison.projectiveSpaceTwistEmbedding :
    ProjectiveSpaceTwistEmbeddingStatement.{u}
```

that is: for every scheme `S`, all `n k : ℕ` and every module `F` on `X = ℙⁿ_S =
projectiveSpaceOver n S`, there are `N`, a bilimit bicone in `X.Modules` on `N` copies of
`F(k) = (twistFunctor (projectiveSpaceTwistingSheaf n S) k).obj F`, and a monomorphism from `F`
to its point. The proof takes `N = n + 1` and the map `F ⟶ F(k)ⁿ⁺¹` whose `i`-th component is
`f ↦ f ⊗ xᵢᵏ`, where `x₀, …, xₙ` are the homogeneous coordinates. It uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

This is the standard argument: on the standard open `D₊(xᵢ)` the section `xᵢᵏ` trivializes
`𝒪(k)`, so the `i`-th component is an isomorphism there, and the `D₊(xᵢ)` cover `X`.

## Notation

- `𝒪(1) = projectiveSpaceTwistingSheaf n S`, the pullback of the twisting sheaf on projective
  space over `Spec ℤ` along `projectiveSpaceOver.toIntegralAtUniverse n S`.
- `D₊(xᵢ) = AlgebraicGeometry.StacksProjectiveSpace.standardOpen n S i`.
- `tensorFunctor X` is the tensor product of `𝒪_X`-modules
  `Stacks.SheafOfModules.Tensor.sheafTensor` as a bifunctor, written with the ring sheaf that the
  tensor powers `Stacks.Ample.tensorPowModule X L d` use. The twist `F(k)` is by definition
  `F ⊗ tensorPowModule X 𝒪(1) k`.

The helper declarations below live in the namespace
`Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistEmbeddingProof`.

## Restriction to an open subscheme and tensor products

Fix an open immersion `j : X ⟶ Y`.

- `restrictTensorNatIso j` is a natural isomorphism, in both factors, between "tensor on `Y`,
  then restrict along `j`" and "restrict both factors, then tensor on `X`". It is assembled from
  `Scheme.Modules.restrictFunctorIsoPullback j` (restriction is pullback along `j`) and
  `Stacks.PullbackTensorIso.pullbackTensorIso` (pullback commutes with tensor products).
- `RestrictIso j f` says that `(Scheme.Modules.restrictFunctor j).map f` is an isomorphism. The
  lemmas `RestrictIso.of_isIso`, `RestrictIso.of_iso_hom`, `RestrictIso.of_iso_inv`,
  `RestrictIso.comp`, `RestrictIso.cancel_left` and `RestrictIso.cancel_right` record that this
  property holds for isomorphisms, is closed under composition, and can be cancelled against an
  isomorphism.
- `restrictIso_uncurry_map`: if both components of a morphism of pairs satisfy `RestrictIso j`,
  so does its tensor product. By naturality of `restrictTensorNatIso j`, the restricted map is
  conjugate to the tensor product of the two restricted maps, an isomorphism in the product
  category (`NatIso.isIso_map_iff`, `isIso_prod_iff`).
- `restrictIso_tensorObj_map` (`A ⊗ g`) and `restrictIso_tensorMap_app` (`f ⊗ B`) are the
  special cases with one identity factor; the identity factor's tensor map is an isomorphism, and
  is cancelled.

`Langlands.AlgebraicGeometry.Picard.CocycleGluing.app_presheaf_map` states that a morphism of modules commutes with restriction of sections,
elementwise.

## Multiplication by the coordinates

- `coordSection S n i : Γ(𝒪(1), ⊤)` is the pulled-back coordinate
  `Stacks.TwistPullbackPinned.pullbackCoordSection _ i`.
- `coordHom S n i : 𝒪_X ⟶ 𝒪(1)` is the morphism corresponding, under
  `SheafOfModules.unitHomEquiv`, to the family of restrictions of `coordSection S n i`
  (`Stacks.SheafOfModules.sectionsOfTopOfRingSheaf`). `coordHom_app_one` computes its value on
  `1`, and `coordHom_app` its value on any section `a`: `a • xᵢ|_W` (by
  `Scheme.Modules.Hom.app_smul`).
- `standardOpen_le_nonvanishingOpen`: `D₊(xᵢ)` lies in the nonvanishing locus of `xᵢ`
  (`Stacks.NonvanishingOpen.nonvanishingOpen`), from
  `Stacks.TwistPullbackPinned.mem_nonvanishingLocus_coordGlobalSection` and its pullback form
  `Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections`.
- `restrictIso_coordHom`: `coordHom S n i` restricts to an isomorphism on `D₊(xᵢ)`. By
  `Scheme.Modules.Hom.isIso_iff_isIso_app` it suffices that each component on an open
  `W ⊆ D₊(xᵢ)` (the image of an open of `D₊(xᵢ)`, `Scheme.Opens.ι_image_le`) is bijective. That
  component is `a ↦ a • xᵢ|_W` by `coordHom_app`, bijective by
  `Stacks.NonvanishingSpelling.bijective_smul` because `W` lies in the nonvanishing locus.
- `coordPow S n i k : 𝒪_X ⟶ 𝒪(k)` is defined by recursion on `k`: for `k = 0` it is the
  identification `tensorPowModuleZeroIso`; for `k + 1` it is
  `𝒪_X ≅ 𝒪_X ⊗ 𝒪_X ⟶ 𝒪(k) ⊗ 𝒪(1) ≅ 𝒪(k + 1)`, the middle map being
  `coordPow S n i k ⊗ coordHom S n i` and the isomorphisms `tensorModulesRightUnitor`,
  `tensorPowModuleOneIso`, `tensorPowModuleAddIso` and `tensorPowModuleCongr`.
  `restrictIso_coordPow` proves by induction on `k` that it restricts to an isomorphism on
  `D₊(xᵢ)`, using the closure lemmas above and `restrictIso_coordHom`.
- `coordTwistHom F k i : F ⟶ F(k)` is `F ≅ F ⊗ 𝒪_X ⟶ F ⊗ 𝒪(k)`, the second map being
  `F ⊗ coordPow S n i k`; `restrictIso_coordTwistHom` shows it restricts to an isomorphism on
  `D₊(xᵢ)`.

## The theorem

`X.Modules` is abelian, so it has finite biproducts (`Abelian.hasFiniteBiproducts`, made a local
instance). The proof of `projectiveSpaceTwistEmbedding` takes `N = n + 1`, the biproduct bicone
`biproduct.bicone` on `n + 1` copies of `F(k)` with `biproduct.isBilimit`, and
`ι = biproduct.lift (coordTwistHom F k ·)`.

For `Mono ι` it applies `Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_app_injective`:
it suffices that `ι` is injective on sections over every open `U`. Let `s₁, s₂ ∈ Γ(F, U)` have
the same image. The opens `U ∩ D₊(xᵢ)` cover `U` (from
`AlgebraicGeometry.StacksProjectiveSpace.iSup_standardOpen_eq_top`), so by the sheaf property
(`TopCat.Sheaf.eq_of_locally_eq'`) it suffices that `s₁` and `s₂` agree on each
`U ∩ D₊(xᵢ)`. There, `coordTwistHom F k i` is bijective on sections
(`Stacks.AlgebraicGeometry.ProjTwistMono.bijective_app_of_isIso_restrict` with
`restrictIso_coordTwistHom`), and the image of the restriction of `sⱼ` under it is the `i`-th
component of the restriction of `ι sⱼ` (`biproduct.lift_π` and `Langlands.AlgebraicGeometry.Picard.CocycleGluing.app_presheaf_map`). These agree
for `j = 1, 2`, hence so do the restrictions of `s₁` and `s₂`.
