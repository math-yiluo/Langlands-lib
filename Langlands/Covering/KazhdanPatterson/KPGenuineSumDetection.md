# Character detection for sums of genuine subquotients

`KPGenuineSumDetectionStatement` assumes a set detects the character of each nonzero finite-length smooth representation with a prescribed genuine coefficient action. It proves `DetectsSubquotientSums` for any family of representations with that coefficient action. The detected sums allow multiplicities.

This is an internal step for applying covered Levi star detection to the exponent argument in Flicker–Kazhdan, *Metaplectic correspondence*, §21. The genuine action descends to subquotients. Take the finite product of the selected irreducible subquotients. It is of finite length, retains the genuine action coordinatewise and is nonzero since the index set is nonempty. `kpFiniteProductDistribution` proves admissibility and additivity of its character by induction using the exact sequence separating one factor. Detection on this product therefore gives the required nonzero local value for the sum.
