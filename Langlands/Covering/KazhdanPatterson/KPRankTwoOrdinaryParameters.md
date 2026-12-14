# Ordinary spherical parameters in rank two

`KPHasUnramifiedPair χ z` expresses the two unramified characters as
$\chi_i(a)=z_i^{\operatorname{ord}(a)}$ with the normalized integer valuation.
In particular the entries of $z$ are their values on any uniformizer.

`KPRankTwoOrdinaryParametersStatement` formulates the local identification
needed to pass from equality of Euler polynomials to a principal series
component in `KPOutsidePrincipalPair`. It combines the unramified spectral
presentation of an ordinary cuspidal realization with local genericity in
rank two. The latter is relevant because the spherical constituent at an
exceptional ratio is nongeneric.

Fix a number field with compact `AdeleQuotient`, a cuspidal operator realization
$S$ for $\mathrm{GL}_2$, an attached spectral system $t$, and bicontinuous
isomorphisms between the two completion models respecting the field embeddings.
At all but finitely many places outside the exceptional set of $t$, take any
pair as above with Euler polynomial equal to that of $t$ at this place. The
statement requires that the ratio of the two characters differ from both the
normalized absolute value and its inverse, and that the full normalized
principal series pulled back along the specified completion isomorphism be a
local component of $S$. Both orders of the tuple are allowed. This file
states the result without proving it.
