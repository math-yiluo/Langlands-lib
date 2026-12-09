# The real similitude slice as a linear Lie group

The real slice of a finite-dimensional nonzero rational algebra with involution
consists of the real similitudes with multiplier \(1\) or \(-1\).
`realSliceUnitsEquiv` identifies it with the subgroup of units \(u\) of the real
algebra satisfying \(u\sigma(u)\in\{1,-1\}\). The norm equation recovers the
multiplier through the topological embedding of the real scalars.

The finite algebra operator norm keeps the module topology. Exponentiation
carries a skew element \(X\) into the slice with multiplier \(1\), since the
involution sends \(\exp X\) to \(\exp(-X)\). Near zero the norm of \(\exp X\)
avoids \(-1\). If its norm is \(1\), then \(\exp(\sigma(X))=\exp(-X)\).
The local injectivity of the ambient exponential gives \(\sigma(X)=-X\).
These two implications establish `IsExpLieAlgebra` with tangent space `realSkew`.
