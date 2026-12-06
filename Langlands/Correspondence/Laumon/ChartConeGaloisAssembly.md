# Galois equivariance of the pushforward exchange of vanishing cycles

This module proves that the pushforward exchange of vanishing cycles on strict
charts is compatible with the arithmetic actions. It is the Galois law used in
`VanishingCyclesNaturalProperExchangeProof`.

## General lemmas

- `Langlands.DerivedCone.cone_action_intertwining`: intertwining of actions on
  cones. Let `E : Rc ⋙ T₂ ⟶ T₁ ⋙ Rcs.mapTriangle` be an exchange of triangle
  functors. Let `gal₁`, `gal₂` be exchanges of `T₁`, `T₂` along endofunctors,
  joined by squares `bcC`, `bcS`, such that the cube of third vertices commutes
  at `B₁` (hypothesis `hstep1`). Let `β : B₂ ⟶ Rc B₁` intertwine maps
  `α₂ : G₂ B₂ ⟶ B₂` and `α₁ : G₁ B₁ ⟶ B₁` through `bcC` (hypothesis `hstep2`).
  Then the third vertex of `T₂ β` followed by `E` intertwines the actions
  "`gal` followed by the cone map of `α`" on the two sides, through `bcS`. The
  proof combines `hstep1` and `hstep2` with the naturality of `E` and `gal₂`
  (`triangle_naturality_hom₃`).
- `Langlands.DerivedCone.transport_action_intertwining`: transport of an
  intertwining along isomorphisms. Suppose a map `V = m ≫ t` and actions `a₁`,
  `a₂` are obtained from `n`, `e`, `φ₁`, `φ₂` by conjugating with isomorphisms.
  If `n ≫ e` intertwines `φ₂` and `φ₁` through a square `bcS`, then `V`
  intertwines `a₂` and `a₁` through `bcS`. The proof uses the naturality of
  `bcS` to move the conjugating isomorphism across it.

## Strict charts

Let `v : X₁ ⟶ X₂` be a morphism of charts over `Spec A`, with strict-chart map
`c`, special-fibre map `cₛ`, and a Galois automorphism `σ` fixing `ι`.

`strictChartConeGaloisChase` is the statement on specialization cones. For
`B` on `X₁`, consider the composite of:

1. the third vertex of the cone map of the base change map of the projection
   square `strictChartProjectionSquare` at `B`;
2. the pushforward exchange `strictChartConePushforwardExchange`.

This composite intertwines the arithmetic actions of the two strict charts on
the specialization cones, through the base change map of the Galois square of
the special fibres. On each chart the action is the Galois exchange followed by
the cone map of the identification `L(g_σ)^*(pr^* B) ≅ pr^* B` coming from
`strictChartGalois_projection`. The statement is an instance of
`cone_action_intertwining`:

- `hstep1` is `strictChartConePushforwardGalois`;
- `hstep2` is `strictChartProjection_baseChangeMap_galois`.

Both come from the module `Langlands.Correspondence.Laumon.ChartConePushforwardGalois`.

`chosenChartPushforwardExchange_galois` passes to the chosen vanishing-cycles
triangles. It assumes systems of maps `S₁`, `S₂` on the two charts with two
properties:

- the maps of `S₂` are transported from `chartSpecializationCone`;
- the actions of `S₁` and `S₂` are transported from the action triangles
  `chartActTriangle`.

The system given by `exists_isSystem_strictChartConeSystem` has both
properties. Under these assumptions, the map
`vanishingCyclesArithmeticExchange`, built from the third vertices of
`chosenChartPushforwardExchange`, intertwines `S₂.act` and `S₁.act` through the
base change map of the Galois square of the special fibres.

The proof applies `transport_action_intertwining` to
`strictChartConeGaloisChase`. Its conjugation hypotheses come from three
sources:

- the transport formulas for the maps and actions;
- the formula `chosenChartPushforwardExchange_hom₃`;
- `chartActTriangle_hom₃_eq_galoisExchange`, which identifies the third vertex
  of the action triangle with the Galois exchange followed by the cone map of
  the identification above.

The concrete terms are checked with `exact_opaque_unfolding` (module
`Langlands.Tactic.OpaqueElaboration`), with the derived functors and the large
constants treated as opaque.
