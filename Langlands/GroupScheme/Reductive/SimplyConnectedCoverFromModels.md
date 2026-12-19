# Simply connected central covers from covers of pinned models

Module `Langlands.GroupScheme.Reductive.SimplyConnectedCoverFromModels`.

## Mathematical content

A reductive group scheme is étale-locally isomorphic to a pinned split model
(`AffinePinnedAtlas.ofReductive`). This module reduces the existence of simply connected
central covers to the case of pinned models, together with a functoriality property.

Suppose each pinned affine model `M` whose geometric fibres are semisimple has a central
isogeny `C_M ⟶ M.group` from a reductive group scheme `C_M` with simply connected geometric
fibres. Suppose further that every isomorphism between pullbacks of two models to a common
scheme lifts to the corresponding pullbacks of their covers. Then every reductive group
scheme `G` with semisimple geometric fibres, over any scheme `S`, admits a central isogeny
from a reductive group scheme with simply connected geometric fibres.

In particular this gives `AffineSimplyConnectedCentralCoverStatement`, the case
`S = Spec A` (B. Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2(i), existence
part).

## Declarations

- `ModelCoverFamily`: a structure whose fields describe, for every
  `M : AffinePinnedModel` and every proof `hM` that the geometric fibres of `M.group` are
  semisimple:
  - `cover M hM : GroupScheme M.base` with `hom M hM : cover M hM ⟶ M.group`;
  - `isReductive`, `isFibrewiseSimplyConnected` and `isCentralIsogeny`;
  - `exists_lift`: for `f : T ⟶ M.base`, `g : T ⟶ N.base` and every isomorphism
    `e : M.groupOver f ≅ N.groupOver g`, there is
    `e' : (baseChange f).obj (cover M hM) ≅ (baseChange g).obj (cover N hN)` with
    `e'.hom ≫ (baseChange g).map (hom N hN) = (baseChange f).map (hom M hM) ≫ e.hom`.
- `AffinePinnedChart.model_isSemisimple`: for a chart `C` of a reductive `G` with
  semisimple geometric fibres, the model group `C.model.group` has semisimple geometric
  fibres.
- `ModelCoverFamily.chartCovers F A hG hss : A.CentralCovers`: the covers of the chart
  models of a pinned affine atlas `A`, composed with the inverse chart isomorphisms.
- `ModelCoverFamily.exists_simplyConnectedCentralCover F hG hss`: for `G` over any `S`, with
  `hG : IsReductive G` and `hss : ∀ s, IsSemisimple (geometricFiber G s)`, there are `C` and
  `π : C ⟶ G` with `IsReductive C`, `IsFibrewiseSimplyConnected C` and
  `IsCentralIsogeny π`.
- `ModelCoverFamily.affineSimplyConnectedCentralCover F :
  AffineSimplyConnectedCentralCoverStatement`.

This file does not construct a `ModelCoverFamily`.

## Implemented proof

`AffinePinnedChart.model_isSemisimple` applies `IsReductive.isSemisimple_baseChange` to the
field-valued point `geometricPoint _ x ≫ C.map`. It then transports the result along
`baseChangeCompIso` and the chart isomorphism `C.iso`.

In `chartCovers`, the map to the chart pullback of `G` is `F.hom` followed by
`(A.chart i).iso.inv`. The central isogeny property follows from
`IsCentralIsogeny.comp_iso`. The required lifts come from `F.exists_lift` applied to the
original chart comparison `AffinePinnedChart.comparison`. The lifting equation of
`CentralCovers` follows from the definitions of `comparison` and `identify`, by cancelling
the chart isomorphisms.

`exists_simplyConnectedCentralCover` applies
`AffinePinnedAtlas.CentralCovers.exists_simplyConnectedCentralCover` of
`Langlands.GroupScheme.Reductive.AffinePinnedAtlasCentralCover` to these chart covers of
the atlas `AffinePinnedAtlas.ofReductive hG`. The affine statement is its special case.
