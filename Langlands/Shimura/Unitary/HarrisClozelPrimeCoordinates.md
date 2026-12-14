# Local coordinates of the division group at a rational prime

`primeDivisionFactor` takes a point over a rational completion to the division group at one place of the CM field. It takes the unit in the completed algebra, projects it to that place by `PlaceTensor.placeUnitsEquiv` and returns to group scheme coordinates.

## Origin and proof

The construction compares two decompositions already used for the division group. The trace comparison uses `divisionPrimeProduct`, which groups CM places by their restrictions to the totally real subfield. The linear spherical algebra uses the direct decomposition over all CM places above the rational prime.

For a tower of number fields, `placeTensorEquiv_tower` follows on pure tensors from `PlaceTensor.placeTensorEquiv_tmul` and `CompletionTower.completionMap_comp`, then on arbitrary tensors by additivity. Passing to units gives `primeDivisionFactor_tower`. Thus `finitePlacesAboveTower` and the product formula for a sigma type reindex `divisionPrimeProduct` as the product of the tests at the direct coordinates. This works for every enumeration of places of the intermediate field.

For an unramified chart, `completionProjection_division` computes the matrix of the direct coordinate by cancelling the affine point equivalence with its inverse. Expanding the rational coset product in `completionStandard` and mapping its values into the complex numbers gives `completionStandard_division` by `rationalStandardHecke_apply`. Consequently `divisionPrimeProduct_eq_standard` identifies the two tests if the chosen CM factor uses the standard element of index $i$ and every other factor above that prime uses index zero in the specified splittings.
