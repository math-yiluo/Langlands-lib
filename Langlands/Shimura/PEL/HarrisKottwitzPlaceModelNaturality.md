# Naturality of specialization at a finite place along morphisms of models

Smooth and proper base change identifies the cohomology of the geometric
generic fibre of a smooth proper model with the cohomology of its geometric
special fibre. This module proves that the identification commutes with the maps
on cohomology induced by a morphism of models together with a map of
coefficients. Hecke correspondences between levels of a Shimura tower induce
such maps of models.

## Mixed pullbacks

Fix schemes `X` and `Y`, a morphism `Φ : Y ⟶ X`, a commutative ring `R`, an
étale sheaf of `R`-modules `𝓕` on `X`, an étale sheaf of `R`-modules `𝓖` on `Y`,
and a sheaf map `a : Φ^* 𝓕 ⟶ 𝓖`.

- `modelCoefficientChange a q` is the coefficient map
  `(q ≫ Φ)^* 𝓕 ⟶ q^* 𝓖` for `q : Y₁ ⟶ Y`. It is the inverse of the canonical
  comparison `q^* Φ^* 𝓕 ≅ (q ≫ Φ)^* 𝓕` followed by `q^* a`.
- `modelMixedPullback a n g hg` is defined for `p : X₁ ⟶ X`, `q : Y₁ ⟶ Y` and
  `g : Y₁ ⟶ X₁` with `g ≫ p = q ≫ Φ`. It is the map
  `H^n(X₁, p^* 𝓕) ⟶ H^n(Y₁, q^* 𝓖)` given by the model cohomology pullback
  `modelCohomologyPullback 𝓕 n g hg` into `H^n(Y₁, (q ≫ Φ)^* 𝓕)`, followed by
  `modelCoefficientChange a q`.

`modelCoefficientChange_pullback` shows that the coefficient change commutes
with cohomology pullback along a map `w : Y₂ ⟶ Y₁` with `w ≫ q₁ = q₂`. Here
`𝓖` is pulled back over `Y`, and `𝓕` over `X` through `q₁ ≫ Φ` and
`q₂ ≫ Φ`. The proof combines naturality of `modelCohomologyPullback` in the
model sheaf with the pasting law `projectionInverseImageIso_paste` for
inverse-image comparisons.

`modelMixedPullback_square` takes a square with `u : X₂ ⟶ X₁` over `X`,
`w : Y₂ ⟶ Y₁` over `Y`, maps `g₁ : Y₁ ⟶ X₁` and `g₂ : Y₂ ⟶ X₂` over `Φ`, and
`w ≫ g₁ = g₂ ≫ u`. In this square, the mixed pullback along `g₁` followed by the
model pullback of `𝓖` along `w` equals the model pullback of `𝓕` along `u`
followed by the mixed pullback along `g₂`. The proof applies
`modelCoefficientChange_pullback` and then `modelCohomologyPullback_square`
over `X`.

## Maps of local fibres

Let `v` be a finite place of a number field `F`, with valuation ring `O`.
Let `fX : X ⟶ Spec O` and `fY : Y ⟶ Spec O` be schemes over `O`, and let
`Φ : Y ⟶ X` satisfy `Φ ≫ fX = fY`. Let `A` be the ring of integers of the
spectral valuation on an algebraic closure of the completion `F_v`; it is
strictly henselian, and `placeGeometricSpecializationIso` works with base
changes to `A`. The morphism `Φ` induces

- `placeStrictModelMap`, the map of base changes to `A`;
- `placeCompletedGenericFibreMap`, the map of their geometric generic fibres
  over the algebraic closure of `F_v`;
- `placeGeometricSpecialFibreMap`, the map of their geometric special fibres.

Each is a map of fibre products with identity maps on the bases. The lemmas
`_fst` and `_snd` record its compatibility with the two projections.
`placeGeometricSpecialFibreMap_over` states that the special fibre map lies over
`Φ` through the projections `placeGeometricSpecialProjection`.

## Naturality of specialization

`placeGeometricSpecializationIso_modelNaturality` assumes the following:

- `X` and `Y` are smooth and proper over `O`, and `Φ ≫ fX = fY`;
- `X̄` and `Ȳ` are pullbacks of `fX` and `fY` along the geometric generic point
  `Spec F̄ ⟶ Spec O`, given by commutative squares that are pullbacks;
- `Φ̄ : Ȳ ⟶ X̄` satisfies `Φ̄ ≫ p̄X = p̄Y ≫ Φ` for the projections to `X` and
  `Y`, and `Φ̄ ≫ s̄X = s̄Y` for the projections to `Spec F̄`;
- `𝓕` on `X` and `𝓖` on `Y` are finite locally constant étale sheaves of
  `R`-modules, with `N • 𝟙 𝓕 = 0` and `N' • 𝟙 𝓖 = 0` for nonzero natural numbers
  `N` and `N'` whose images in `O` are units;
- `a : Φ^* 𝓕 ⟶ 𝓖` is a map of étale sheaves of `R`-modules on `Y`.

Under these assumptions, in every degree `n`, the specialization isomorphisms
`placeGeometricSpecializationIso` of `X` and `Y` intertwine the mixed pullback
along `Φ̄` with the mixed pullback along `placeGeometricSpecialFibreMap`.

The specialization isomorphism is the composite of three model cohomology
pullbacks. The first goes to the completed geometric generic fibre, which maps
to `X̄` through the pullback property. The second is the inverse of the
restriction from the strict model to that fibre, and the third is the
restriction to the geometric special fibre. Each of the three squares is an
instance of `modelMixedPullback_square`. The square for the completed generic
fibre commutes because `X̄` is a pullback, using `Φ̄ ≫ p̄X = p̄Y ≫ Φ` and
`Φ̄ ≫ s̄X = s̄Y`. The other two squares commute by the projection lemmas of the
fibre product maps.
