# The common unramified scalar extension

The scalar field in the Kottwitz chart is a finite extension of the usual p-adic field. `FrobeniusExtension.scalarCoordinates` realizes it as a product with one component over the completion `BaseField p`, in the form needed for the relative groups of Clozel (1990), §6.1, pp. 282–285.

The algebra structure uses the canonical identification of the rational completion with the p-adic field. Transport of normalized valuations along this topological field equivalence reduces the comparison to the orders of the images of p-adic elements. These agree because the two absolute ramification indices are one. Exponentiating the order recovers the nonzero valuations, and zero is checked separately.

`transportGenerator` and `isCyclicAlgebra_transportGenerator` extend the scalar transport calculation of `SimilitudeGlobalRealizationCyclic` to independent universes. Conjugation of the generator is injective on automorphisms, so it preserves order. The compatible scalar maps transport both the dimension and the fixed element condition. Applying this calculation to the singleton product gives `scalarGenerator_cyclic`. Evaluation by `scalarEquiv` intertwines this generator with the given arithmetic Frobenius.
