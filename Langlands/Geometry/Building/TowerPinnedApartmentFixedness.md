# Fixedness of a pinned lift through a normal intermediate field

`IntegerValuationBuildingData.centralizerCompatiblePinning` chooses a compatible pinning on the given presentation of the centralizer.

`IntegerValuationBuildingData.pinnedApartmentExtension_tower_galoisFixed` transports the normalized pinned lift from the iterated base change to the direct base change. The lift is fixed over the intermediate field by the fixed-apartment theorem for pinned scalar extension. Its torus and field restriction along the canonical centralizer factor gives the original intermediate root function multiplied by the ramification index. Multiplying the values preserves the restricted-character invariance, so `KPApartmentData.galoisFixed_transport_of_intermediate_restriction` gives fixedness over the ground field.

`IntegerValuationBuildingData.CentralizerPinnedChart` records the embedding, its chart and equivariance, its affine direction, and the restriction and fixedness laws used by the descent comparison.
