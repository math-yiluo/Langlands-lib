# The root metric and affine segments

`KPBuildingAssignment.IsAvailableFor.rootMetricRealization` gives a complete
nonpositively curved metric on the reduced building in a valid assignment,
together with the isometry of every translated apartment chart for the
Euclidean root metric. The construction follows Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §4.2.

The distance is `ValuationBuildingData.buildingDist`, computed in a
common apartment. The Tits system at a chamber and the apartment axioms
give the distance comparisons and `exists_apartmentRetraction` supplies
the retractions. `IsRetractionBuildingDistance.isRetractionGluedDistance`
gives the metric and its nonpositive curvature. Completeness and
continuity of rational-point orbits follow from the corresponding
apartment and stabilizer results. The witness retains the distance formula
in every translated apartment as a chart isometry.

`ValuationBuildingData.translatedApartmentMap_lineMap_eq` compares two
coordinates for the same affine segment. When the endpoints agree in the
building, the chart isometries give the same distances from the endpoints
at each parameter in the unit interval. The NPC segment uniqueness
argument identifies the two points in the building.
