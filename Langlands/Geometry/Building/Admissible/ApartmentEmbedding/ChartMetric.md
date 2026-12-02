# Chart metrics on the reduced building

This module, `Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartMetric`, gives the
metric input of the proof of KP Proposition 14.4.1(1)
(`Langlands.Geometry.Building.NormalizerApartmentEmbeddingStatement`).

## Contents

| Lean name | Content |
| --- | --- |
| `ApartmentEmbedding.IsChartMetric B m` | A metric `m` on `B.ReducedBuilding` that is nonpositively curved (`Metric.KP.IsNonpositivelyCurved`), invariant under `M(F)`, and such that `dist (g · a) (g · b) = dist a b` for `a, b` in the apartment `A(S)` with its Euclidean root metric (`apartmentMetricSpace`) |
| `ApartmentEmbedding.exists_chartMetric D hD` | For a KP building datum `D` with `D.SatisfiesGroupAxioms`, the reduced building of `D.base` carries a chart metric |

`IsChartMetric` is a predicate on a metric, not a structure carrying data. The last field says
that every translated apartment `g · A(S)` is isometric to `A(S)`, which is how the metric is
used: on a chart `v ↦ h · (φ_* v + y₀)` (`ValuationBuildingData.chartTranslate`), the distance
between the images of `v` and `w` is the norm in `V(S')/V(S')^Φ` of the class of `φ_* (v - w)`.

## Proof as implemented

`exists_chartMetric` uses only published results.

1. A regular point `y` of `A(S)` comes from
   `IsLocallyFiniteReflectionArrangement.exists_regularPoint_closure`. It is applied to the
   affine root arrangement from the apartment axioms
   (`hD.affineRootSystem.apartmentAxioms`). The Tits system clause `hD.titsSystem` at the
   chamber of `y` gives the Tits data needed below.
2. `d := buildingDist D.realization hK` is the building distance on the existing quotient, where
   `hK` is the building clause of `hD.building`. It is computed in a common apartment
   (`Langlands.Geometry.Building.ValuationBuildingDistance`). The published lemmas
   `buildingDist_smul`, `buildingDist_apartmentMap`, `exists_apartmentRetraction` and
   `buildingDist_translatedApartmentMap` show that `d` is an `IsRetractionBuildingDistance`:
   it is `G(F)`-invariant, it restricts to the root metric on `A(S)`, and it has retractions
   onto `A(S)` (KP Lemma 4.2.2 and Proposition 4.2.3).
3. `IsRetractionBuildingDistance.isRetractionGluedDistance`
   (`Langlands.Geometry.Building.ValuationBuildingMetricAssembly`) turns `d` into a metric space
   structure that is nonpositively curved. The fields `smul` and `smul_apartmentMap` of
   `IsChartMetric` are the corresponding fields of the retraction distance.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: the metric on `B(G)` of §4.2
(Lemma 4.2.2 and Proposition 4.2.3, printed p.169). The proof of Proposition 14.4.1 (printed
pp.498–499) uses the action of `V(S/A_G)` on `B(M)_S` (Proposition 9.7.2(1)) and the
Bruhat–Tits fixed point theorem for `B(M)`. In the Library's proof, the chart metric is what
makes the charts of `B(M)_S` agree (`ChartAgreement`) and what turns a fixed point into a
vanishing translation (`Existence`).
