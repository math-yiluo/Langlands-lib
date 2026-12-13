# A uniform character bound for the determinant window

`KPWindowCharacterBoundStatement` isolates the first clause of `KPSquareIntegrableEstimatesStatement`. It concerns the Kazhdan–Patterson covers of positive-rank general linear groups over characteristic-zero nonarchimedean local fields, with the cover data and faithful coefficient character of `KPEllipticOrthogonalityStatement`. Take a genuine irreducible representation square integrable modulo the center, and a locally integrable function representing its character distribution with the specified character values at all regular semisimple points.

Suppose that on the regular semisimple part of each compact set the character norm times the square root of the absolute Weyl discriminant of the projection is bounded. The statement asks for a single bound on this product at all regular semisimple points with determinant order in $[0,rn)$, where $r$ is the rank and $n$ is the covering degree.

The module proves the reduction to this assertion. `kpSquareIntegrableEstimates_of_windowCharacterBound` supplies the second clause by `hasZeroKPNonellipticOrbits_of_squareIntegrable`, which works for arbitrary scaling and vectors. `kpEllipticOrthogonality_of_windowCharacterBound` then applies the coefficient trace reduction, assuming both the window bound and `KPCharacterLocalIntegrabilityStatement`.
