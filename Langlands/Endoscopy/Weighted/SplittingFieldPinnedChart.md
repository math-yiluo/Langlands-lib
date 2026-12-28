# Pinned charts over the separable closure

Let `Ω` be the separable closure of `F` and `φ : Ω ≃ₐ[F] K` a choice of
identification with the splitting field. These lemmas place the lifted pinning
of [SplittingFieldLift](SplittingFieldLift.md) in the `PinnedChart` framework
used by `sep_chart` in [SplittingFieldChart](SplittingFieldChart.md).
Both belong to `Langlands.Endoscopy.Weighted.SplittingFieldLift`.

- `sepDatum_galoisRepresentation`: the character equivalence `sepDatum φ P` of
  the pinning lifted to `Ω` carries the Galois action of `φ ∘ τ ∘ φ⁻¹` on the
  characters of `P` to the Galois representation of `τ` on the geometric
  characters (`datum_galoisRepresentation` and
  `StarActionIndependence.galoisAction_weightMap_apply`).
- `pinnedChart_sep`: if `r ∘ π` is this conjugated Galois action, the lifted
  pinning satisfies `PinnedChart univ r π (sepPin φ P) (sepDatum φ P).weightEquiv`.
  The reflection condition holds with the same root index, since root datum
  equivalences intertwine reflections (`RootPairing.Equiv.weightEquiv_reflection`).
