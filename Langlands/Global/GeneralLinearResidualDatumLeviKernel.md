# Compact coefficient tests for a permutation integral

`datumPermutationDominated` asks for an integrable majorant on the rational
quotient in the intertwining integral. It bounds the integrand in norm for
every right argument in a given compact set, at fixed section and parameter.
`exists_datumPermutationDominated` proves this for an automorphic section
above a regularity threshold. The proof takes a singleton in linear spectral
coordinates in `intertwiningAbsoluteConvergence`.

`datumPermutationOperator_hasCoefficientTests` concerns a continuous family
of target Levi points indexed by one adelic general linear group. Assume
domination, compactness of the additive adelic quotient, and a cuspidal
realization trivial on the split centre. Suppose that along the conjugated
family every normalized source slice, for arbitrary right argument, lies
in the span of translated coefficients of the realization. Then the
normalized output slice along the given family satisfies `HasCoefficientTests`.

This is a specialization of the normalized Levi kernel identity and the
integral criterion `HasCoefficientTests.integral`. The parabolic Haar balance
identity supplies the change of variables in the kernel formula. For each
quotient point the kernel is a scalar multiple of a source slice, with the
right argument determined by that point and the evaluation argument. For
the integral criterion the compact parameter space is a product of the
finite level and the infinite compact group with probability Haar measures.
Composing the continuous family with translated compact points permits the
use of `intertwiningLeviKernelCompactTests_explicit`, which supplies the
integrability needed for the compact tests. The remaining height factor
acts by scalar multiplication.
