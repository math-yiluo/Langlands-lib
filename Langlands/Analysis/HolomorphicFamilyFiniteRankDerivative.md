# Derivatives of holomorphic families of finite rank

The determinant criterion in `HolomorphicFamilyFiniteRank` controls ranks of families of functions with holomorphic entries. If their spans are finite-dimensional on a nonempty open part of a connected open domain, Baire category gives a bound on a smaller open set. The determinant identities for this bound extend to the whole domain by the identity theorem, giving `exists_uniform_finrank_span_of_holomorphic_family`.

`HolomorphicFamilyFiniteRankDerivativeStatement` bounds the rank of the pointwise \(m\)-th derivative of a one-variable holomorphic family of rank at most \(k\) by \(2^m k\). The difference quotient takes values in the sum of the two spans at its evaluation points, which has dimension at most \(2k\). The corresponding determinants vanish in the limit because each entry converges to the derivative and determinants are continuous. Induction applies this estimate to each successive holomorphic derivative.
