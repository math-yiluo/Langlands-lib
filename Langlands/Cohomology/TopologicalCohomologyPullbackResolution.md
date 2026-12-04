# Pullback on topological cohomology computed by right resolutions

The module `Langlands.Cohomology.TopologicalCohomologyPullbackResolution`
computes the pullback on ordinary sheaf cohomology of module sheaves on
topological spaces through right resolutions of the coefficients. It covers the
pullback `cohomologyPullback R f q` and its variants with coefficient maps,
`cohomologyPullbackMap` and `cohomologyPushforwardMap`, of
`Langlands.Cohomology.TopologicalCohomologyPullback`. The resolutions need not
be injective, and the resolution of the new coefficients need not be the
inverse image of the old one. Only a cochain map between the two, lying over
the coefficient map, is required. The cohomology on each side is read through
`AcyclicResolution.resolutionComparison`.

All declarations are in the namespace
`Langlands.Cohomology.TopologicalDerivedSections`. Spaces `X Y : TopCat.{u}`,
the commutative ring `R` and module carriers lie in universe `u`. `f : X ⟶ Y`
is an arbitrary continuous map. Below, `Γ_Y` is the global-sections functor
`Langlands.Sheaf.CompactSupport.globalSections` on `ModuleSheaf Y R`. `f^*` and
`f_*` are the inverse and direct image `TopCat.Sheaf.pullback` and
`TopCat.Sheaf.pushforward`, adjoint through
`TopCat.Sheaf.pullbackPushforwardAdjunction`.

## Pullback through injective resolutions

`cohomologyPullback_resolutionLift` is the topological case of
`homology_derivedComplexComparison_resolutionLift` of
`Langlands.Cohomology.DerivedPlusExactSourceResolution`, with `T = f^*`,
`F = Γ_Y`, `G = Γ_X` and `τ = sectionsPullback R f`. Let `J` be an injective
resolution of `A`, `I'` an injective resolution of `f^* A`, and
`lam : f^*(J^•) ⟶ I'^•` a cochain map such that the inverse image of the
augmentation of `J` followed by `lam` is the augmentation of `I'`. Then for
every `q : ℕ`

```text
(J.isoRightDerivedObj Γ_Y q).inv ≫ (cohomologyPullback R f q).app A =
  homologyMap (sectionsPullback on J^•) q ≫ AcyclicResolution.comparison Γ_X I' lam q
```

The proof unfolds `cohomologyPullback` into the homology of
`derivedComplexComparison` between the identifications
`DerivedPlus.homologyNatIso` and applies the generic result.

## Pullback through arbitrary right resolutions

Fix right resolutions `εA : A[0] ⟶ K^•` on `Y` and `εB : B[0] ⟶ M^•` on `X`
(quasi-isomorphisms from the complexes concentrated in degree `0`, with
complexes indexed by `ℕ`).

`resolutionComparison_cohomologyPullbackMap` treats an inverse-image
coefficient map `b : f^* A ⟶ B`. Let `k : f^*(K^•) ⟶ M^•` be a cochain map with
`mapResolutionAugmentation f^* εA ≫ k = b[0] ≫ εB`. Then for every `q`

```text
resolutionComparison Γ_Y εA q ≫ cohomologyPullbackMap R f q b =
  homologyMap (sectionsPullback on K^• ≫ Γ_X(k)) q ≫ resolutionComparison Γ_X εB q
```

So a cohomology class represented by a cocycle `c` of `Γ(Y, K^•)` is sent to
the class represented by `Γ(X, k)` applied to the section pullback of `c`.

The proof represents the class of `εA` through Mathlib's chosen injective
resolution `J` of `A`, with the lift `μ` of `εA` over the identity
(`resolutionComparison_eq`). It takes the lift `lam` of
`mapResolutionAugmentation f^* J.ι` to the chosen injective resolution of
`f^* A`. Then `f^*(μ) ≫ lam` lifts `mapResolutionAugmentation f^* εA`, by the
naturality `mapResolutionAugmentation_naturality`. `comparison_naturality`
for `k` over `b`, naturality of the termwise section pullback for `μ`, and
`cohomologyPullback_resolutionLift` combine to the stated equation.

`pullbackTranspose` takes a cochain map `k : K^• ⟶ f_*(M^•)` into the termwise
direct image to the cochain map `f^*(K^•) ⟶ M^•` whose degree-`n` component is
the adjoint transpose of `k.f n`. The differentials commute by naturality of
the adjunction bijection on both sides.

`sectionsPushforwardMap R f k` is the cochain map
`Γ(Y, K^•) ⟶ Γ(X, M^•)`, the termwise section pullback followed by global
sections of `pullbackTranspose R f k`. `sectionsPushforwardMap_f` shows that its
degree-`n` component is `Γ_Y (k.f n)`, read through the definitional equality
`Γ(Y, f_* M^n) = Γ(X, M^n)`. The proof writes the section pullback as global
sections of the adjunction unit and uses `homEquiv_unit`.

`resolutionComparison_cohomologyPushforwardMap` treats a direct-image
coefficient map `a : A ⟶ f_* B`. Let `k : K^• ⟶ f_*(M^•)` be a cochain map
with `εA.f 0 ≫ k.f 0 = a ≫ f_*(εB.f 0)` in degree `0`. Then for every `q`

```text
resolutionComparison Γ_Y εA q ≫ cohomologyPushforwardMap R f q a =
  homologyMap (sectionsPushforwardMap R f k) q ≫ resolutionComparison Γ_X εB q
```

The hypothesis on `k` is stated in degree `0` rather than as an equation of
cochain maps, because no `Functor.Additive` instance for the direct image
`TopCat.Sheaf.pushforward` is available, so the termwise direct image of the
complex `B[0]` is not used. The proof transposes the degree-`0` equation by
naturality of the adjunction bijection, which gives the hypothesis of
`resolutionComparison_cohomologyPullbackMap` for `pullbackTranspose R f k` and
the transpose of `a`. That is the coefficient map defining
`cohomologyPushforwardMap`.

## Use

With `sectionsPushforwardMap_f`, the last result computes pullback on ordinary
cohomology by a map of resolutions given on global sections. A typical case is a
resolution by sheaves of differential forms, with `k : K^• ⟶ f_*(M^•)` given by
pulling back forms along `f`. When the terms of both resolutions are acyclic
for global sections, the comparison maps are isomorphisms, so the pullback on
cohomology becomes the map induced on the cohomology of the complexes of global
sections.

## Provenance

The module is an internal result about the Library's construction of pullback
on ordinary sheaf cohomology through derived categories. It asserts no external
literature theorem. Mathematically it is the standard fact that the map on
sheaf cohomology induced by a continuous map and a coefficient map can be
computed by any map between acyclic resolutions lying over the coefficient map.
It is proved here for the comparison maps `resolutionComparison`, which
`Langlands.Cohomology.AcyclicResolution` defines for arbitrary right
resolutions.

## Checks

`lean_check` compiles the module without errors or warnings.
`resolutionComparison_cohomologyPushforwardMap`, which depends on the other
results of the module, uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
