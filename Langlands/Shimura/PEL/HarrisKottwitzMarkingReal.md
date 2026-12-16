# The real class of a marking

Let the rational entry be elliptic in a Harris division algebra. For a
`VirtualReference.Marking` the self-adjoint unit comparing the reference
polarization to the pullback of the second polarization represents the
trivial class over the reals. The scalar in `VirtualChange.Equivalent` can
be taken to be one.

The proof of `Marking.equivalent_real` identifies the fixed field in the
reference CM field as totally real using `virtualFieldCM` and
`virtualReferenceConjugation`. The reference adjoint identity restricts to
self-adjointness on that field. Applied to the marking identity,
`DualWitness.positive_of_polarization_factor` gives `Marking.fixedUnit_positive`,
which proves positivity of the
coefficient at every real embedding.

`exists_real_fixed_sqrt` adapts the coordinate argument of
`exists_harrisRealCentralSquareRoot` to a field commuting with one specified
element. In the real tensor product of the field, `TotallyReal.tensorEquiv`
defines `positiveTensorRoot` by taking the positive square root at every
embedding. The identity `positiveTensorRoot_mul_self` gives its square. Tensor induction shows
that the image of the whole tensor product commutes with the specified
element and is fixed by the extended involution. Applying this construction
to the inverse coefficient gives the required commuting change of basis.
