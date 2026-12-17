# The ordinary distribution with prescribed local Haar measures

`kpTraceLinearOperator.distribution` gives the contribution of one ordinary
cuspidal class to the trace of a cut tensor operator. It uses the associated
central character, triviality on the split centre, spherical vectors outside
`V`, and the given irreducible admissible local components on `V`.
The tensor must satisfy `kpTraceLinearRegularity`, the continuity and support
conditions, and the usual integral unit condition at almost all places.
Its finite factors are specified multiples of the local tests on `V` and
`scaledLinearUnit` off `V`. The infinite product is a specified smooth compact
kernel.

The result is the product of the finite distribution characters for the
prescribed measures, the infinite operator trace, and a common scalar
`kpTraceLinearDistributionScale`. This scalar is the product of

- the normalization `kpTraceLinearCompressionScale` from the split integral,
  central cutoff and ordinary spectral decomposition,
- the product of `kpTraceLinearMultipliers`, given by the selected factors
  on `V` and inverse central volumes of the integral subgroups elsewhere,
- the product over `V` of the ratios of transported local Haar measures to
  the prescribed ones.

With positive selected multipliers, nonzero split normalization, Haar central
measures and a discrete central subgroup, the scalar is nonzero. The proof
uses `kpTraceLinearTailUnit_scale` with the trivial character and positivity
of the Haar ratios. The scalar is unchanged when the central test varies with
its central Haar measure fixed.

This formula derives from `kpTraceLinearOperator.compression`. Density of the
number field identifies the supplied continuous completion maps with
`kpTraceCompletion`. The outside fixed vectors supply a spectral system with
exceptional set contained in `V`. Evaluation at the identity shows that the
finite multipliers equal one almost everywhere for the cofinite filter.
`kpTraceCompletion.tensor` then gives the pullback to the restricted test.
The local smoothness and supercuspidality hypotheses give the regularity of
the adelic test and vanishing of its required constant terms. Finally
`BaseChange.distribution_smul_measure` converts each character using the
uniqueness of Haar measure up to scale.
