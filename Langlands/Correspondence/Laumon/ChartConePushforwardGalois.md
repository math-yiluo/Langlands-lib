# The Galois cube of the pushforward exchange of specialization cones

This module takes the right mate of the Galois cube of the pullback exchange
(`strictChartConeGaloisCube`). The result is the Galois compatibility of the
pushforward exchange of specialization cones along a map of strict charts.

## General lemmas

- `Langlands.CategoryTheory.exchangeRight_counit`: the counit transpose of
  Mathlib's `Adjunction.exchangeRight` of a square of left adjoints is the
  square followed by the counit.
- `Langlands.CategoryTheory.comp_map_inv_eq_of_hom_comp`: from
  `c₂ ≫ m ≫ n = x ≫ F.map c₁`, with a left inverse `c₂'` of `c₂` and a right
  inverse `c₁'` of `c₁`, it follows that `m ≫ n ≫ F.map c₁' = c₂' ≫ x`.
- `Langlands.DerivedCone.triangleExchangeRight_hom₃_counit`: the counit
  transpose of the third vertex of `triangleExchangeRight` is the third vertex
  of the original square followed by the counit.
- `Langlands.DerivedCone.triangleExchangeRight_cube`: right mates of a cube of
  triangle functors. Let `e` be a square of triangle functors between left
  adjoints, with right mate `E`. Let `γ₁`, `γ₂` be exchanges of the triangle
  functors along endofunctors, joined by squares `qC`, `qD` of left adjoints
  whose right mates are `bc`, `bd`. If the cube of third vertices commutes,
  then so does the square of the third vertices of the right mates. The proof
  applies `mate_cube` (module `Langlands.CategoryTheory.MateCube`), with the
  counit equations given by the two previous lemmas.

## Strict charts

Let `v : X₁ ⟶ X₂` be a morphism of charts over `Spec A`, with strict-chart map
`c`, special-fibre map `cₛ`, and a Galois automorphism `σ` fixing `ι`.

`strictChartConePushforwardGalois` states that, on third vertices, the
pushforward exchange `strictChartConePushforwardExchange` along `c` commutes
with the Galois exchanges `chartGaloisExchange` of the two strict charts. The
comparison goes through the base change maps `CondensedRing.baseChangeMap` of
the Galois square of the strict charts and of the Galois square of their
special fibres.

The proof applies `triangleExchangeRight_cube` to `strictChartConeGaloisCube`.
It uses that `strictChartConePushforwardExchange` is by definition the right
mate `triangleExchangeRight` of `strictChartConePullbackExchange`, and that the
base change maps are by definition `Adjunction.exchangeRight` of the pullback
comparisons. The tactic `exact_opaque_unfolding` (module
`Langlands.Tactic.OpaqueElaboration`) checks the resulting term while treating
the derived functors and the large constants as opaque.

`strictChartProjection_baseChangeMap_galois` relates two base change maps:

- the base change map of the projection square
  `strictChartProjectionSquare`, pulled back along the Galois automorphism of
  the target strict chart and followed by the base change map of the Galois
  square;
- the base change map of the projection square itself.

They agree up to the identifications `leftDerivedUpperStarCompOfEq` of the
pullbacks along `g_σ ≫ pr = pr` (`strictChartGalois_projection`). The proof
applies the pasting law `baseChangeMap_app_paste_hom_of_eq` and cancels the
identification isomorphisms with `comp_map_inv_eq_of_hom_comp`.
