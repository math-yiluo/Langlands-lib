# Compact continuation from full-domain integrals

The meromorphic families in Steps 1 and 2 of AGIKMS, Theorem 6.5.1,
start with standard intertwining integrals. This module passes from
`Plancherel.StandardCompactRationalOn` to the input of `IntegralSeries`
on the same character set. The construction also accepts a specified
denominator for the unnormalized integral.

Suppose \(c\) clears a family \(T\) of compact operators on a set
\(\Omega\) and is nonzero there. For each vector in an algebraic basis
of the source, extend the finite regular expansion of \(cT\) to all
characters using `polynomialExtension`. Extend these values linearly to
the source. Each vector has finite support in the basis, so its image
is again a finite sum of regular functions times fixed vectors.
Equality with \(cT\) on the basis proves equality on the full source
over \(\Omega\). `extendCompact` gives this construction without a
uniqueness claim outside \(\Omega\).

`IntegralData.ofFullCleared` uses the two radicals before Weyl translation,
the quotient measure compatible with their Haar data, the squared
modulus identity and full convergence for each twist in \(\Omega\).
`StandardIntegral.ofFull` gives the required weak integral. The compact
operator for this integral is the one in the polynomiality hypothesis.
The scalar fraction \(a/d\) is then applied by `ofRatio`, with \(d\)
nonzero on \(\Omega\).

`IntegralData.ofFull` chooses \(c\) from `StandardCompactRationalOn`.
The resulting denominator on the mixed family is
\(c(\chi_p)d(\chi_p)\). For \(\chi_p\in\Omega\), `ofFull_integral`
identifies the arrow with the translated integral followed by the fixed
inducing identification and multiplication by \(a(\chi_p)/d(\chi_p)\).
The mixed twists must be entire and map an initial neighborhood into
\(\Omega\). These are the hypotheses used by `IntegralSeries` for
continuation along the mixed parameters.
