# Source descent of étaleness from the étale Hom sheaf property

The étale sheaf property for morphisms implies source descent of étaleness
in the localized analytic category.

```lean
SaturatedAtlasPresentation.localizedEtaleSourceDescent_of_etaleHomSheaf
  (hSheaf : EtaleHomSheafStatement.{u, v}) :
  LocalizedEtaleSourceDescentStatement.{u, v, w}
```

The field may be trivially normed. The field universe `u`, the space
universe `v` and the index universe `w` of the covering family are
independent. The localized category is `LocalizedCategory.{u, v, v}`.
The full-recognition argument uses atlas indices in the space universe.

## Shrinking around a fibre

`t1Space_of_locallyHausdorff` from `EtalePointFaithfulness.FibreIsolation` shows that a space in which every point has a
Hausdorff neighbourhood is `T₁`. If `x` specializes to `y`, a Hausdorff
neighbourhood of `y` contains both points. In that subspace the same
specialization forces equality. This applies to atlas presentations, so
finite subsets of their spaces are closed.

`AffinoidAtlasPresentation.StrongHom.IsFiniteOver.exists_open_preimage_subset`
considers a map `g` finite from a set `E` to an open set `T`. If an open
set `D` contains the whole fibre in `E` over `z ∈ T`, there is an open
`T' ⊆ T` containing `z` with `E ∩ g⁻¹(T') ⊆ D`. Choose a Hausdorff
neighbourhood `H` of `z` and finitely many recognized affinoids `W`
whose union is a neighbourhood of `z` inside `interior H ∩ T`.
Each `E ∩ g⁻¹(W)` is a recognized affinoid, hence compact. The image of
`(E ∩ g⁻¹(W)) ∖ D` is compact in `H` and misses `z`. It is the trace on
`H` of a closed set `t_W` missing `z`. Intersect the interior of the union
of the `W` with `T` and all the complements of the `t_W` to obtain `T'`.

## Pointwise descent for strong maps

`AffinoidAtlasPresentation.StrongHom.isEtaleAtAllPieces_of_etaleHomSheaf`
considers strong maps `q` and `f` between saturated presentations of
affinoid atlases. Suppose `q` and `c = q.saturatedComp f _ _` are étale over
all pieces. Fix a point `y` of the source of `q` and set `x = q(y)` and
`z = c(y)`.

1. `strongEtaleLocallyFiniteEtale` gives open finite étale restrictions of
   `c` from `E₀ ∋ y` to `T₀` and of `q` from `D ∋ y` to `U`.
   `IsFiniteOver.finite_fibre` makes the points of `E₀` over `z` other
   than `y` a finite closed set `F`. Choose a Hausdorff neighbourhood
   `Hₓ` of `x`.
2. `IsFiniteOver.exists_small` shrinks the restriction of `c` to a finite
   map from `E₁` to `T₁` with `y ∈ E₁ ⊆ E₀ ∩ D ∖ F` and
   `q(E₁) ⊆ interior Hₓ`. The same theorem shrinks the restriction of
   `q` to a finite map from `D₁ ∋ y` to `U₁` with `D₁ ⊆ E₁`.
3. The fibre of `E₁` over `z` is `{y}`. The closed-image argument gives
   an open `T₂ ∋ z` in `T₁` with `E₂ = E₁ ∩ c⁻¹(T₂) ⊆ D₁`. Then
   `E₂ = D₁ ∩ q⁻¹(U₁ ∩ f⁻¹(T₂))`. This identity makes `E₂` a full
   inverse image in each of the two finite restrictions.
4. Global étaleness upgrades both finite restrictions to finite étale
   ones by `IsEtaleAllPieces.isFiniteEtaleOver`. The image `V = q(E₂)`
   is open by `IsEtaleAllPieces.isOpenMap` and Hausdorff as a subspace
   of `Hₓ`. Restrict the target of `q` to `V` to obtain the surjective
   finite étale restriction from `E₂` to `V`.
5. The inclusion of the open domain `E₂` in the full recognition of
   its ambient space is étale by `etale_openDomain_fullRecognition`.
   Compose it with the étale map given by `etale_fullRecognition_iff q`.
   Now `finiteEtaleOver_of_source_factorization` uses the étale Hom sheaf
   property to recognize the intermediate affinoids and conclude that
   `f` is finite étale from `V` to `T₂`. Since `x ∈ V`,
   `IsLocallyFiniteEtaleAt.isEtaleAtAllPieces` gives étaleness over all
   pieces at `x`.

## Passing to the localized category

`isEtaleAtAllPieces_of_strongEtale_comp` applies the pointwise result to
saturated presentations. The functor
`compatibleFunctor ⋙ CompatibleAtlasPresentation.saturationFunctor`
identifies the canonical saturation of a composite with the saturated
composite. Thus strongly étale `j` and `j ≫ f` give étaleness of the
extension of `f` at each `j(y)`.

For a right fraction `ψ` with étale localized arrow and an actual map
`f` with `localizedRightFraction ψ ≫ localizationFunctor.map f` étale,
this composite has a right fraction with the same denominator and
numerator `ψ.f ≫ f`. The equivalence of fraction étaleness with strong
étaleness of the numerator gives the hypotheses of the saturated
pointwise lemma. `isEtaleAtAllPieces_of_localized_etale_comp` uses this
argument after presenting any localized cover arrow `g` by a right
fraction. The formula `localizedSpaceFunctor_map_rightFraction`
identifies the resulting image point with the image under `g`.

Finally, present `F` by a right fraction `φ`. A point in the source of
its numerator maps along the denominator to a point covered by some
`q i`. Transport that cover arrow through the inverse of the localized
denominator isomorphism. The transported arrow is étale, hits the
chosen point, and has étale composite with the mapped numerator. The
pointwise localized lemma gives strong étaleness of the numerator
at that point. Applying this to every point and using
`localizedFractionEtale_iff` proves étaleness of `F`.

## Sources

The finite morphisms used here follow the description by exact affinoid
preimages in Berkovich, *Étale cohomology for non-Archimedean analytic
spaces* (1993), Lemma 1.3.7 and the definition following it. The local
finite étale structure is from §3.3. The affinoid descent step corresponds
to Conrad and Temkin, *Non-archimedean analytification of algebraic
spaces* (2009), Lemma 3.2.1 and the discussion following it.
`FiniteEtaleOverSourceFactorization` implements the quotient and
recognition argument for the open restrictions used here.
