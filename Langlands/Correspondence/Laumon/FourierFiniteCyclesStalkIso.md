# The finite Fourier stalk restriction is invertible

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesStalkIso`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.FourierFiniteCyclesExchangeThird`.

## Statement

- `isIso_finiteFourierStalkRestriction`. Let `T` be functorial vanishing-cycles maps on the
  identity chart of the trait `S_a` (`T.IsFunctorial`). Let `t` be a third component of a proper
  exchange along the strict finite chart at the chart kernel of `K`
  (`IsFiniteFourierExchangeThird ℓ ψ a K t`). Assume the trait restriction map
  `finiteFourierTraitRestrictionMap ℓ ψ κ a K` is an isomorphism, and the restriction of the
  vanishing cycles `RΦ(B_K[1])` to the open `A × s̄` is zero. Then the restriction
  `finiteFourierStalkRestriction ℓ T ψ a K t : RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` is an
  isomorphism. This is the isomorphism of Laumon, *Transformation de Fourier, constantes
  d'équations fonctionnelles et conjecture de Weil* (Publ. Math. IHÉS 65, 1987), (2.3.2) and
  Proposition (2.3.2.1). It combines the proper base change for vanishing cycles (SGA 7 XIII
  (2.1.7.1)) with the support of `RΦ(B_K[1])` at infinity.

## Proof

`finiteFourierStalkRestriction` is the composite of three maps:

- `L(s̄)^*` of `T.map (finiteFourierTargetComparison ℓ ψ a K) ≫ t`. The comparison is invertible
  by `isIso_finiteFourierTargetComparison` (module `FourierFiniteCyclesComparison`). `T.map`
  preserves isomorphisms (`isIso_map_of_isFunctorial`). `t` is invertible by
  `isIso_of_isFiniteFourierExchangeThird` (module `FourierFiniteCyclesExchangeThird`);
- a pullback compositor, which is invertible;
- the restriction to `(∞, s̄)` of the counit of the special-fibre map, invertible by
  `isIso_finiteFourierInfinityCounit` (module `FourierFiniteCyclesGeometry`).
