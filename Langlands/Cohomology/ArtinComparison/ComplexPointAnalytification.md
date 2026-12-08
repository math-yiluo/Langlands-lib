# Analytification of modules over the complex point

This module shows that over the one-point scheme `Spec ℂ`, analytification of modules is an
equivalence: the unit of the adjunction `complexModuleAnalytificationAdjunction` is an
isomorphism. The base point is `complexBasePoint`, the scheme `Spec ℂ` regarded as an object of
`Over (Spec (.of ℂ))` through its identity morphism.

## Declarations

- `SheafOfModules.isEquivalence_pushforward_of_isIso`: let `eqv : C ≌ D` be an equivalence of
  categories whose functor and inverse are continuous for Grothendieck topologies `J` on `C` and
  `K` on `D`, and let `φ : S ⟶ (eqv.functor.sheafPushforwardContinuous RingCat J K).obj R` be an
  isomorphism of sheaves of rings. Then the pushforward of sheaves of modules along `φ`
  (`SheafOfModules.pushforward φ`) is an equivalence of categories.

  Proof. Mathlib's `SheafOfModules.pushforwardPushforwardEquivalence` builds the equivalence from
  `φ` and a ring map `ψ` in the other direction, given two compatibilities between them. Here `ψ`
  is the unit of the adjunction `eqv.toAdjunction.sheafPushforwardContinuous` at `R`, followed
  by the pushforward of `inv φ`. The first compatibility is a simplification; the second follows
  from the naturality of `inv φ` at the unit of `eqv`.

- Instances for `complexBasePoint`: its set of complex points and its underlying space are
  subsingletons, and it has a complex point. The map `complexPointToScheme complexBasePoint` from
  complex points to the underlying space is therefore an isomorphism
  (`isIso_complexPointToScheme_basePoint`), since a continuous map between subsingletons that
  are both nonempty is a homeomorphism. The structure morphism is smooth
  (`smooth_complexBasePoint`), being the identity.

- `complexAnalytification_bijective_basePoint`: for every open `U` of `Spec ℂ`, the
  analytification map `complexAnalytification complexBasePoint U` from regular to holomorphic
  functions is bijective. Injectivity is the Library's `complexAnalytification_injective` for
  smooth complex schemes. For surjectivity: if `U` contains no complex point, the holomorphic
  function is `0`, which is the image of `0`. Otherwise the value `c` of the holomorphic function
  at the unique complex point is a constant, and the restriction to `U` of the pullback of `c`
  along the structure morphism analytifies to it
  (`complexLocalValue_res`, `Langlands.AlgebraicGeometry.PointManifold.localValue_base`).

- `isIso_complexAnalytificationRingMap_basePoint`: the morphism of sheaves of rings
  `complexAnalytificationRingMap complexBasePoint` is an isomorphism, because it is bijective
  on the sections over every open.

- `isEquivalence_complexModuleAnalytificationRightAdjoint_basePoint`: the right adjoint
  `complexModuleAnalytificationRightAdjoint complexBasePoint` is an equivalence, by
  `SheafOfModules.isEquivalence_pushforward_of_isIso` applied to the equivalence of categories of
  opens induced by the homeomorphism `complexPointToScheme complexBasePoint`
  (`TopologicalSpace.Opens.mapMapIso`) and to the isomorphism
  `complexAnalytificationRingMap complexBasePoint`.

- `isIso_complexModuleAnalytificationAdjunction_unit_basePoint`: the unit of
  `complexModuleAnalytificationAdjunction complexBasePoint` is an isomorphism. An adjunction
  whose right adjoint is an equivalence has an equivalence as left adjoint
  (`Adjunction.isEquivalence_left_of_isEquivalence_right`), and then its unit is an
  isomorphism.

## Use

`Langlands.Cohomology.ArtinComparison.ProjectiveCoherentGlobalSections` uses the invertibility
of the unit at the base point to pass from the comparison of direct images along the structure
morphism `X ⟶ Spec ℂ` to the comparison of global sections on `X`.
