# Geometric coefficient transitions as mixed pullbacks over models

Let a geometric family of coefficient sheaves be pulled back from a generic family,
and let the generic family extend to models. This module shows that the geometric
transition maps are then the mixed pullbacks of
[HarrisKottwitzPlaceModelNaturality](HarrisKottwitzPlaceModelNaturality.md) over the
models. The comparison is one coherence computation with the inverse-image
comparisons `projectionInverseImageIso`.

## Comparison of coefficients

For `π : V ⟶ U`, `j : U ⟶ M`, a sheaf `𝓜` of `R`-modules on `M` and an isomorphism
`e : j^* 𝓜 ≅ S`, `geometricModelComparison π j e` is the isomorphism
`π^* S ≅ (π ≫ j)^* 𝓜` given by `π^*` of the inverse of `e` followed by the comparison
`π^* j^* 𝓜 ≅ (π ≫ j)^* 𝓜`. `geometricModelComparison_hom` records this formula.

## Setting

All schemes lie in one universe `u`, and `R` is a commutative ring in that universe.
There are three layers of schemes and two morphisms in each:

- models `Φ : MX ⟶ MY`;
- generic fibres `T : UX ⟶ UY` with maps `jX : UX ⟶ MX` and `jY : UY ⟶ MY`
  satisfying `jX ≫ Φ = T ≫ jY`;
- geometric fibres `T̄ : VX ⟶ VY` with maps `πX : VX ⟶ UX` and `πY : VY ⟶ UY`
  satisfying `πX ≫ T = T̄ ≫ πY`.

No other hypothesis is made on the schemes or maps. `geometricModel_comm` derives
`T̄ ≫ πY ≫ jY = (πX ≫ jX) ≫ Φ`, so `T̄` lies over `Φ` through the composites
`πX ≫ jX` and `πY ≫ jY`.

## Coherence of the square comparison

`squareInverseImageMap_eq_model` treats the square comparison
`T̄^* πY^* N ⟶ πX^* T^* N` of `squareInverseImageMap` (from
`Langlands.Geometry.EtaleCoefficientDiagramPullback`) at `N = jY^* 𝓜Y`, for any
sheaf `𝓜Y` on `MY`. The theorem identifies it with the composite of comparisons
that passes through the inverse images along `πY ≫ jY`, `(πX ≫ jX) ≫ Φ`,
`πX ≫ jX` and `jX`, and through the square `jX ≫ Φ = T ≫ jY`. The proof composes
both sides with the comparison `πX^* T^* jY^* 𝓜Y ≅ ((πX ≫ jX) ≫ Φ)^* 𝓜Y`, which is
an isomorphism. It then applies the pasting law `projectionInverseImageIso_paste`
three times and the transport lemmas `projectionInverseImageIso_congr_comp` and
`projectionInverseImageIso_congr_top`.

## Transitions

Let `𝓜X`, `𝓜Y` be sheaves on `MX`, `MY` and `SX`, `SY` sheaves on `UX`, `UY`, and fix
isomorphisms `eX : jX^* 𝓜X ≅ SX` and `eY : jY^* 𝓜Y ≅ SY`. Fix a generic transition
`τ : T^* SY ⟶ SX` and a model map `a : Φ^* 𝓜Y ⟶ 𝓜X`. Assume that `jX^* a` equals the
composite

`jX^* Φ^* 𝓜Y ≅ (T ≫ jY)^* 𝓜Y ≅ T^* jY^* 𝓜Y ⟶ T^* SY ⟶ SX ⟶ jX^* 𝓜X`

of the two comparisons, `T^*` of `eY`, `τ`, and the inverse of `eX`. This is the
component of `modelGenericTransition` of
[HarrisKottwitzModelCoefficientTransition](HarrisKottwitzModelCoefficientTransition.md)
at a single index. On a smooth trait model with finite locally constant `𝓜X`, that
module gives such an `a` and shows that it is unique.

- `geometricModelTransition_coefficients` concerns the geometric transition
  `T̄^* πY^* SY ⟶ πX^* SX`, which is the square comparison followed by `πX^* τ`. The
  theorem shows that, composed with `geometricModelComparison πX jX eX`, it equals
  `T̄^*` of `geometricModelComparison πY jY eY`, followed by the comparison
  `T̄^* (πY ≫ jY)^* 𝓜Y ≅ ((πX ≫ jX) ≫ Φ)^* 𝓜Y` and by the coefficient change
  `modelCoefficientChange a (πX ≫ jX)`. In the proof, `(πX ≫ jX)^* a` is rewritten as
  `πX^*` of `jX^* a` up to comparisons, the hypothesis on `jX^* a` is substituted,
  `eY` is moved across the square comparison by naturality, and the coherence
  theorem above finishes the computation.
- `geometricModelTransition_cohomology` is the consequence in cohomology. Take
  cohomology of each degree `n` on `VX` and `VY`, assuming derived categories for
  sheaves on `VX`, on `VY` and for `R`-modules. Then pullback along `T̄` with the
  geometric transition as coefficient map, followed by the comparison on `VX`, equals
  the comparison on `VY` followed by `modelMixedPullback a n T̄`. This follows from
  naturality of the cohomology pullback `cohomologyPullback` and the coefficient
  identity.

The construction is derived; no published source is followed. It applies to towers
whose geometric coefficient diagrams are pulled back from arithmetic ones, such as
`CoefficientDiagram.pullback`, whose transitions have exactly the form
`squareInverseImageMap` followed by an inverse image of the arithmetic transition.
