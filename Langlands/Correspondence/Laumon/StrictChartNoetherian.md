# Noetherianity of the strict charts

Module `Langlands.Correspondence.Laumon.StrictChartNoetherian`, namespace
`Langlands.Henniart.Laumon`.

## Notation

These are the objects of `Langlands.Correspondence.Laumon.NearbyCycles` and
`Langlands.Correspondence.Laumon.Traits`. `R^nr = endStrictRing k` is the strict target ring and
`S^nr = endStrictTrait k = Spec R^nr` the strict target trait. For a ring map
`ι : A →+* R^nr` and `f : X ⟶ Spec A`, `X^nr = strictChart ι f = X ×_{Spec A} S^nr` is the
strict chart, with structure map `strictChartStructure ι f : X^nr ⟶ S^nr`. Its special fibre is
`strictChartSpecial ι f = X^nr ×_{S^nr} Spec (R^nr/(t))`, and `traitNearbyModel ι f` is its
nearby-cycles model. The model's total space is `X^nr`, and its geometric generic fibre is
`(X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_s`.

## Statements

The hypotheses are that `strictChartStructure ι f` is locally of finite type and quasi-compact.
For all but the last statement, `R^nr` is also assumed to be a discrete valuation ring.

- `isNoetherian_endStrictTrait`: `S^nr` is noetherian.
- `isNoetherian_strictChart`: `X^nr` is noetherian.
- `isNoetherian_strictChartSpecial`: the special fibre `X^nr ×_{S^nr} Spec (R^nr/(t))` is
  noetherian.
- `isNoetherian_traitNearbyModel_total`: the total space of `traitNearbyModel ι f` is
  noetherian.
- `isNoetherian_traitNearbyModel_generic`: the geometric generic fibre of `traitNearbyModel ι f`
  is noetherian. This needs no assumption on `R^nr`.

## Proofs

Each scheme is locally of finite type and quasi-compact over the spectrum of a noetherian ring,
hence locally noetherian (Mathlib's `AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian`)
and quasi-compact (`QuasiCompact.compactSpace_of_compactSpace`). Such a scheme is noetherian
(`AlgebraicGeometry.IsNoetherian.mk`).

- `S^nr` is the spectrum of a discrete valuation ring, which is noetherian, so instance search
  finds `IsNoetherian S^nr`.
- `X^nr` lies over `S^nr` by the structure map.
- The special fibre lies over `Spec (R^nr/(t))` by the second projection, which is locally of
  finite type and quasi-compact as a base change of the structure map. `R^nr/(t)` is a quotient
  of a noetherian ring.
- The total space of the nearby-cycles model is `X^nr` by definition.
- The geometric generic fibre lies over `Spec Ω_s`, the spectrum of a field. The two projections
  of the iterated pullback are locally of finite type and quasi-compact, as base changes of the
  structure map (`MorphismProperty.of_isPullback`).

## Provenance

These are standard facts (finite type over a noetherian base implies noetherian), stated for
the Library's strict charts. `#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
