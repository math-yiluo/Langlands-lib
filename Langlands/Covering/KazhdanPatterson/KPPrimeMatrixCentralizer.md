# Matrix centralizers in prime dimension

`kpPrimeMatrixCentralizer` supplies the finite-dimensional algebra for rescaling the principal unit in the prime block of Kazhdan–Patterson (1986), §5. It holds over any field. If $S$ has irreducible characteristic polynomial in prime dimension $d$, every nonscalar matrix $B$ commuting with $S$ also has irreducible characteristic polynomial.

Every nonzero matrix commuting with $S$ is invertible by the invariant image argument in `IrreducibleCharpoly`. Polynomials in $B$ commute with $S$, so a product of two such polynomials can vanish only if a factor vanishes. This proves primality of the minimal polynomial. The characteristic polynomial is a power of that polynomial by `BushnellKutzko.charpoly_eq_pow_of_aeval_pow_eq_zero`. Its degree is prime and the minimal polynomial cannot have degree one since $B$ is nonscalar. The exponent is therefore one.

In characteristic $p$, `kpCentralizer_pow_char` also proves that any commuting matrix $U$ of $p$-power order is the identity, without the prime dimension hypothesis. Indeed $U-I$ is nilpotent, so cannot be invertible.
