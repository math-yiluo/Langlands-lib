# Rescaling a principal unit in prime dimension

`kpPrimeUnitRescaling` constructs the matrix shift used in the prime block of Kazhdan–Patterson (1986), §5. Let $S$ and $U$ be commuting integral matrices of prime size. Suppose that $S$ has irreducible reduction, $U$ reduces to the identity and $U$ is nonscalar. For any uniformizer $\pi$ the result writes
$$ U=\eta(I+\pi^k b), $$
where $\eta$ is a scalar principal unit, $k$ is a natural number and $b$ is an integral unit with irreducible reduction.

Take $\eta=U_{00}$. The matrix $M=\eta^{-1}U-I$ is nonzero and integral, and its first diagonal entry vanishes. Normalize by an entry of greatest absolute value and put its unit factor back into the normalized matrix. This yields $M=\pi^k b$ with $b$ integral and nonzero modulo the maximal ideal. The first diagonal entry remains zero, so the reduction cannot be scalar. It commutes with the reduction of $S$. The centralizer results in `KPPrimeMatrixCentralizer` give both irreducibility and invertibility modulo the maximal ideal, and the adjugate formula gives an integral inverse.
