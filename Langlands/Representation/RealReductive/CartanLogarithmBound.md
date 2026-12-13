# Logarithms of conjugated exponentials

`exists_bound_log_conjugates` extends the resolvent estimate of `UnitaryExponentialOrbitalGerm` to a finite-dimensional real algebra. It gives a uniform bound for $e(X)$ whenever $X$ is sufficiently small, $e$ is a real algebra automorphism, and $e(\exp X)$ belongs to a prescribed compact set.

Write $y=\exp X$ and $z=1+t(y-1)$. For small $X$ the whole segment lies in the domain of the local inverse of the exponential. Its logarithm $Z$ commutes with $z$, hence with $y-1$ for nonzero $t$, and at zero $Z=0$. Put $W=(y-1)\exp(-Z)$. The curve $\exp(rW)z$ has derivative $y-1$ at zero and local logarithm $rW+Z$. This computes the derivative of the logarithm along the segment as $(y-1)z^{-1}$. Integration recovers $X$.

Apply $e$ to the integral. The determinant of left multiplication on the original segment is greater than one half for all small $X$, uniformly in $t$ by compactness. This determinant is preserved by $e$. Intersecting the given compact set with the closed conditions that these determinants be at least one half gives a compact set of endpoints where every segment consists of units. The transformed integrands are uniformly bounded there by continuity.
