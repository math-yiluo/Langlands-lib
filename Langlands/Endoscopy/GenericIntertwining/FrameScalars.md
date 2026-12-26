# Analytic properties of the frame normalizers

This module analyzes the factors in the classical comparison of
AGIKMS v3, Theorem 1.8.1 and §§1.7, 2.1–2.3. The two results concern
the actual function `WeylWeights.normalizer` for every ordered pair
of parabolics in the frame with the prescribed Levi.

`ArthurNormalization.rankOneFactor_meromorphic` combines meromorphicity
of the two shifted Euler factors with analyticity of the conditional
epsilon values. It applies to a continuous Weil–Deligne pair in the
given conventions. By the frame weight partition the normalizing factor
is a finite product of these functions composed with the linear block
exponents. `meromorphic_normalizer` therefore gives meromorphicity at
each point of the complex line.

For the separate modulus comparison, `ReflectedPair` requires equality
of the absolute values of the Euler factors at \(s,\bar s\) and of the
absolute values of the quotients
\(\epsilon(s+1/2)/\epsilon(s)\) at those same parameters, for every
complex \(s\). `norm_rankOneFactor` combines the Euler comparisons at
\(s\) and \(1+s\) with that quotient identity. The calculation uses
totalized division and needs no pointwise Euler nonvanishing.

`OppositeWeights` requires negation to exchange the two differences
of nilradical weight sets. When the direction is real, the exponent
for the negative weight is the complex conjugate of the original
exponent at an imaginary parameter. `norm_normalizer` reindexes the
finite product by negation and applies the rank-one comparison. It
assumes `ReflectedPair` for each weight of the forward difference and
its negative. Verification of these local comparisons and the
opposition of the actual weight sets is separate from meromorphicity.
