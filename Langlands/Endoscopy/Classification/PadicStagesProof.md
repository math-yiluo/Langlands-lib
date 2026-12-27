# Proof of the local and late steps at fixed standard degree

`Langlands.Endoscopy.Classification.padicStages` proves [`PadicStagesStatement`](PadicStages.md).

Apply `binaryRows` with the row principles. This gives `ComponentEarly` and unitarity on the tempered range. `componentBoundary` gives the packet inputs from the smaller conclusions. With the restricted comparison and the co-tempered relations, `MixedInput.allParameters` now gives the relations everywhere.

For `unitary_off_global`, take a non-tempered parameter outside `GlobalCase`. Non-temperedness forces positive degree, so the key fails `DistinctGood`. If the parameter is co-tempered, `chartInduction` uses the catalogue, charts and ordinary trace formula to give positivity and unitarity. Otherwise specialize the mixed construction with the packet inputs and the co-tempered part of the current relations. Apply `positive_of_properRow` to this mixed row and the general linear strings. This proves the local assertion before using any current earlier global realization.

For the remaining cases apply `lateInput_of_earlier` to all current relations and the earlier realization. Each key in `GlobalCase` now has a discrete fibre with the extracted identities. `unitary_members` gives unitarity of its occurrences. Together with the local assertion this proves the second late step. Apply the two steps successively and specialize at degree four to the mixed plane, using the two nontrivial actions established in `MixedPlane`.
