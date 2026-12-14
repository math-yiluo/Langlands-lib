# Detecting the Borel Jacquet quotient with regular tests

Let $E$ be a $p$-adic field and $ρ$ an irreducible admissible complex representation of $\mathrm{GL}_{r+1}(E)$. Suppose the integral diagonal fixed space in its unnormalized Borel Jacquet quotient is nonzero. `exists_regular_split_pair` constructs two Schwartz–Bruhat functions. With spherical Haar measure their convolution has nonzero distribution character on $ρ$. Every product of points from their respective supports has separable characteristic polynomial, as does every point of the convolution support.

## Origin and proof

`jacquetDiagonal` packages `borelJacquetDiagonalAction` as a monoid homomorphism by restricting the Levi action. The fixed space is finite dimensional by `finiteDimensional_borelJacquetFixed`. The diagonal with entries $\varpi^{-i}$ for $0\le i\le r$ acts invertibly. If all its positive power traces vanished, `RealReductive.isNilpotent_of_complex_power_traces` would make it nilpotent, contradicting nontriviality. A positive power gives a strictly decreasing weight. Applying `regularElementaryJacquetTrace_of_identity` with `regularElementaryJacquetTrace` gives nonvanishing for the corresponding regular elementary test, since its residue cardinality factor is nonzero.

Every support point of that test is conjugate to a diagonal matrix with distinct entry valuations. Conjugation preserves the characteristic polynomial, and its linear factors are distinct. As in `HarrisClozelDivisionExceptionalTests`, use the normalized indicator of a compact open subgroup of right invariance as the second factor. Convolution returns the original function, and right invariance keeps each product of support points inside its support.
