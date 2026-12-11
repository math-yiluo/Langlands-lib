# Degree-zero graded sections over a point

This module identifies the degree-zero graded piece of a module object placed in
degree zero, over the point `Spec k`, with its module of global sections. All
declarations are in the namespace `Langlands.Geometry.LambdaAdicRealization`.
The derived categories of module objects on the pro-étale site are the
localizations `HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2}`,
installed as a local instance as in `Langlands.Geometry.LambdaAdicRealization`.

Here `PointMod ℓ k` is the category of module objects over the condensed ring
\(\underline{\overline{\mathbb Q}_\ell}\) on \((\operatorname{Spec} k)_{\text{proét}}\),
`pointSections ℓ k` is its global sections functor `Hom(𝟙, -)` with values in
`ULift ℚ̄_ℓ`-modules, and `gradedHom ℓ k n` is the functor
`Hom_D(𝟙⟦n⟧, -)` on its derived category, all from the weil-conjectures package
(`TraceFormula.PointFiberFunctor`, `TraceFormula.PointTrace`).

## Declarations

* `unitSingleIso ℓ k`. The unit of the derived category of `PointMod ℓ k` is the
  unit module placed in degree zero: the component of
  `DerivedCategory.quotientCompQhIso` at the single complex of `𝟙_`.
* `ringHom_ofBijective_symm_apply`. For a bijective ring map `f`,
  `f ((RingEquiv.ofBijective f hf).symm x) = x`.
* `pointScalar_comp_unitSingleIso ℓ k c`. The action of a scalar
  `c : ℚ̄_ℓ` on the unit of the derived category (`pointScalar ℓ k c`) corresponds
  under `unitSingleIso` to the degree-zero image of the action on the unit module
  (`pointUnitEndRingHom ℓ k c`).
* `uliftScalars ℓ`. The ring map `ℚ̄_ℓ →+* ULift ℚ̄_ℓ` inverse to `ULift.ringEquiv`.
* `pointSectionsHom`, `pointSectionsMk`, `pointSectionsHom_smul`. The identity
  between global sections, restricted along `uliftScalars`, and morphisms
  `𝟙 ⟶ M`; scalar multiplication is precomposition with
  `pointUnitEndRingHom ℓ k c`.
* `gradedHomZeroSingleEquiv ℓ k M`. A `ℚ̄_ℓ`-linear equivalence from the global
  sections of `M`, restricted along `uliftScalars`, to
  `(gradedHom ℓ k 0).obj ((DerivedCategory.singleFunctor _ 0).obj M)`.
* `gradedHomZeroSingleIso ℓ k`. The natural isomorphism
  `DerivedCategory.singleFunctor (PointMod ℓ k) 0 ⋙ gradedHom ℓ k 0 ≅
  pointSections ℓ k ⋙ ModuleCat.restrictScalars (uliftScalars ℓ)`.

## Proofs

**Scalars.** `pointScalar ℓ k c` is defined in the package through the bounded
constructible subcategory and the conjugation by the unit isomorphism `ε` of the
monoidal localization functor `DerivedCategory.Qh`. That `ε` is the identity, and
the inclusion of the bounded constructible subcategory is fully faithful, so its
map on endomorphism rings of the unit is bijective. Unfolding the scalar along
`ringHom_ofBijective_symm_apply` reduces the claim to the naturality of
`DerivedCategory.quotientCompQhIso` at the single-complex image of
`pointUnitEndRingHom ℓ k c`.

**The equivalence.** A global section `g : 𝟙 ⟶ M` goes to
`(shiftFunctorZero _ ℤ).hom ≫ unitSingleIso.hom ≫ single₀.map g`; the inverse
takes a graded morphism, composes with the inverses of the two isomorphisms and
takes the preimage under the fully faithful functor `single₀`. Additivity is
`Functor.map_add`. Linearity uses `gradedHomHom_smul` from the package, the
scalar compatibility `pointScalar_comp_unitSingleIso` and the naturality of
`shiftFunctorZero`. Both round trips are `Functor.preimage_map` and
`Functor.map_preimage` after cancelling the isomorphisms. Naturality in `M`
(`gradedHomZeroSingleIso`) is `Functor.map_comp` and associativity.

## Mathematical origin

For a module \(M\) over \(\overline{\mathbb Q}_\ell\) on the point, the
degree-zero cohomology of \(M\) placed in degree zero is
\(\operatorname{Hom}_D(\mathbf 1, M[0]) = \operatorname{Hom}(\mathbf 1, M) =
\Gamma(\operatorname{Spec} k, M)\), because the functor to the derived category
from the heart is fully faithful. This is the identification of the stalk
cohomology of a sheaf concentrated in degree zero used in Bhatt and Scholze,
*The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`).
