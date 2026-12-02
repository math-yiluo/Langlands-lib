# Bounded constructibility of strict-chart nearby cycles with rational ℓ-adic coefficients

The theorem `Langlands.Henniart.Laumon.strictNearbyCyclesBoundedConstructible` proves
[`StrictNearbyCyclesBoundedConstructibleStatement`](IsolatedNearbyCyclesSummandReductionStatement.md)
in universe `u`. For a prime `ℓ` different from the characteristic of the finite field `k`, a
strict chart locally of finite type and quasi-compact over `Spec (endStrictRing k)`, and a bounded
constructible `ℚ̄ℓ`-complex `K` on the chart, `traitNearbyModel` sends `K` to a bounded
constructible complex on the special fibre.

## Proof

First use the model `algebraicTraitNearbyModel`, whose geometric generic fibre is over
`algebraicGenericClosure k`. The strict chart is quasi-compact, so it admits a finite affine
open cover by `exists_affineOpens_cover_of_compactSpace`. Its special fibre is noetherian by
base change of the finite-type structure map. By `boundedConstructible_of_openCover`, it
suffices to check bounded constructibility on the inverse images of the affine opens in the
special fibre. The restriction exchange
`NearbyCyclesModel.isIso_pullbackExchange_restrictHom` identifies the restricted nearby cycles
with the nearby cycles of each restricted complex. Each affine open has an affine structure
map to the strict trait, so that map is separated.

On such an open, take the pullback of its total space along
`Spec (strictTraitCompletion k)`, the map from the power-series trait
`Spec ((endConstants k)⟦t⟧)` to the strict trait. The completion map is injective and local,
and the maximal ideal of the strict trait generates that of the power-series ring.
`isPullback_strictChartSpecialConstants` identifies the special fibre with the fibre over
the closed point of the power-series trait, so the two models can use the same special
scheme. The map of geometric generic fibres comes from `algebraicCompletionHom k`,
compatible with the completion map by `algebraicCompletionHom_comp_strict`.
The field `endConstants k` has characteristic `ringChar k`, a prime different from `ℓ`.

The pullback of the restricted complex to the completed chart is bounded constructible.
Its nearby cycles are bounded constructible by the rational finiteness theorem
`NearbyCyclesModel.boundedConstructible_geometricNearbyCycles_obj` in
`WeilConjectures.TraceFormula.Specialization.NearbyFiniteness`.
The rational trait-change theorem
`NearbyCyclesModel.Hom.isIso_pullbackExchange_app_of_isPullback_trait` identifies these
nearby cycles with those before completion. Its constructibility hypothesis is on the
geometric generic restriction of the input, which is bounded constructible by preservation
under derived pullback. The pullback on the common special fibre is along its identity.

After checking all the opens, transport bounded constructibility through
`isIso_nearbyGenericFibreComparison`. This identifies the nearby cycles of the published
`traitNearbyModel`, formed with the separable geometric generic field, with those of the
model formed with the algebraic closure.

## References

- P. Deligne, *Théorèmes de finitude en cohomologie ℓ-adique*, SGA 4½, Lecture Notes in
  Mathematics 569 (1977), Théorème 3.2, p. 244, and Proposition 3.7, p. 247. The two results
  concern torsion nearby-cycle finiteness and change of trait, respectively.
  [SGA 4½, Chapter 7, §3](https://matematicas.unex.es/~navarro/res/sga/SGA%204%20%26%20HALF%20-%20Cohomologie%20Etale.pdf#page=125)
- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  §§6.5 and 6.8, for the pro-étale constructible categories used for the rational
  coefficients. [Author manuscript](https://arxiv.org/abs/1309.1198v2)
