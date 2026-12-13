# The forward integral after averaging

`AdjacentForwardTest` specifies the restriction of the inverse-character Whittaker function to the smaller group. It has reciprocal orbit mass on the standard level and vanishes away from the corresponding unipotent orbit. Conjugating the coefficient of an `IsAdjacentKirillovTest` gives exactly these conditions, since the mass is real and the standard Kirillov inclusion is the upper-left block inclusion.

First choose a level \(l\) deep enough that the larger function is constant on the embedded smaller level. `exists_adjacentForwardLevel` obtains this from a right stabilizer by pulling back along the rank inclusions. The test vector can depend on \(l\). Choose a positive averaging level \(j\) fixing both functions as in `AdjacentExchangeFixed`.

Under `AdjacentNormalization` and row self-duality, `adjacentForwardTest_integral` gives absolute convergence for every complex parameter and value \(\kappa W(1)\) for the corank-one integral of the averaged larger function against this test. The proof uses `adjacentWhittakerAverage_corankOne` to reduce to the normalized last-row evaluation at the shifted parameter, then cancels the positive predecessor orbit mass with its reciprocal.
