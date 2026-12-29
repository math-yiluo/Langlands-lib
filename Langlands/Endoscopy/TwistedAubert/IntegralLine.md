# Continuing an identity from the convergent integral

This module gives a test for the operator identity used in `CompactVariation.normalized_common`. The normalization is `NormalizedIntertwining.IsNormalizedPresentation`. The argument uses its cleared identity and the polynomiality of `RationalFamily.fixedNumerator` in the compact model.

Suppose the direction $d$ of the line $s=zd$ satisfies $\operatorname{Re}(d_i-d_j)\geq 1$ on every inversion $(i,j)$ of the permutation. Suppose two fixed complex-linear endomorphisms $a,b$ of the source and target compact models satisfy

$$M(s)a=bM(s)$$

for every value given by the standard intertwining integral on the line, transported to those models by `fixedMap`. Then `normalized_of_integral` gives the same equality for every normalized value on the line.

For `normalized_num_line`, take a normalized presentation $P$ and the underlying unnormalized presentation $Q$. In a sufficiently positive common chamber the denominator of $Q$ and the normalizing numerator are nonzero. The second assertion uses `IsInversionPairFactors.exists_normalizingNumerator_ne_zero`. By `Separates.meets_chamber`, the line meets the chamber in a neighborhood of a sufficiently large positive real number. The cleared normalization identity makes the numerator of $P$ a scalar multiple of the convergent value of $Q$ there. This calculation also holds at a zero of the denominator of $P$.

For each source vector, both sides of the numerator identity are polynomial functions of the parameter character. `eq_on_line` tests them against an arbitrary algebraic linear functional, uses analyticity of regular functions along the complex line, and applies the identity theorem. The algebraic dual separates vectors, giving equality for every $z$. At a normalized value, multiplying by the reciprocal of the presentation denominator proves the assertion.
