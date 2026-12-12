# Common levels for hyperspecial elementary tests

The cyclic action is continuous because the topology on the similitude group is induced by its matrix units. The action on these units applies a continuous coefficient map to the entries of each matrix and its inverse.

A regular elementary parameter has distinct lower weights. The weight criterion for the standard Levi then forces every block to have one coordinate. The upper block identification transfers this conclusion to each upper component. The two Levis are consequently the diagonal tori.

The singleton shapes identify the two radicals with the upper and lower unitriangular groups. The diagonal congruence subgroup gives the contracting Iwahori subgroup with the full hyperspecial torus intersection. The strict filtrations for the identity and the cyclic action show that both elementary supports are open and both tests are bi-invariant by the first principal congruence subgroups. The level preservation of the action and its inverse identifies the image of the upper first principal congruence subgroup with itself.

The diagonal Levis carry the completed torus charts of
`CompletedSimilitudeTorusCharts`. Their base and upper hyperspecial levels
are the pullbacks of the integral completed level, and the evaluation
formulas intertwine base change and the upper cyclic action with the
fixed-group inclusion and Kottwitz twist. The coefficient maps extend
the upper Levi matrices to the completed torus, and the scalar
evaluations do the same for the multiplier. These facts give
`SimilitudeElementaryParameter.hyperspecialLeviLevel`.

The theorem `similitudeHyperspecialElementaryMatchingAtFixedLevels` applies
the elementary matching input at each regular parameter with this Levi
level and the contracting Iwahori subgroups. The chosen first principal
congruence subgroups are independent of the parameter and provide the
common levels for the matched hyperspecial tests.

The support and level construction applies to the elementary functions in J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), Proposition 3, pp. 520–522, and Proposition 5, p. 523.
