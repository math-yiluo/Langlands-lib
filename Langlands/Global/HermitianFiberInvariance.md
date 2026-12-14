# Isometry invariance of the adelic Hermitian fibers

`adelicFrameFiber` denotes the product of the real chart measure and the
specified finite measure at one rational Hermitian value. For a normalized
family over a simple rational algebra with involution of the second kind,
unit parameter and every nonzero algebra element invertible, assume the
coordinate measures are Haar as in `IsNormalizedFrameFamily.measurePreserving`.
Then each product measure is finite on compact sets and invariant under a
real linear homeomorphism and a finite additive homeomorphism preserving
the respective Hermitian values. The level may be zero.

The proof uses the kernel limit for the sum with all coefficients one.
`measurePreserving_splitFrameAction` gets invariance of the ambient additive
measure from Fourier inversion by choosing a nonvanishing lattice box test
and using `isFrameFourierBox`. The periodized kernel depends only on the two
values. Each approximating integral is therefore invariant by change of
variables. `measurePreserving_of_testLimit` passes this equality to the limit
by uniqueness and compactly supported test functions. Their integrability
gives finiteness on compact sets using continuous cutoffs.

Finally `IsNormalizedFrameFamily.restrict_level` isolates one summand by
restricting to its finite value. Indeed each finite measure is concentrated
on the corresponding level and `finiteLevel_injective` distinguishes the
rational values. This restriction preserves finiteness on compacts and is
stable under the given action, proving the claims for the individual fiber.
