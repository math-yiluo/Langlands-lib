# Transfer of right translation in the compact pairing

The normalized principal series of the reciprocal position characters pairs
bilinearly with the complex standard module. Its compact profiles transform by
the inverse diagonal phase character. Inverting the phase and absolute-value
factorization of the position characters gives the unshifted exponents
\(-t_l\). The normalization adds \((n-1)/2-l\) to each exponent, giving
`dualExponent`. The standard and dual normalized characters multiply to the
Borel modulus, since their position characters cancel and each normalization
contributes a square root of the modulus.

The Lean proof extends an inverse-phase-covariant polynomial profile via the
complex Gram formula. The product of a standard vector and the dual vector
translated on the right by \(g^{-1}\) is smooth and modulus-equivariant.
`ComplexKIntegralInvariance.integral_mul_eq` equates its compact integrals
before and after right translation by \(g\). On the translated side the
inverse translation cancels, so the dual factor restricts to the original
profile. The continuous multiplicative equivalence between unitary matrices
and the unitary subgroup of the matrix units transports their Haar probability
measures by uniqueness.
