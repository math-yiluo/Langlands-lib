# Exact coinduction commutes with cohomology

For a map of Harish-Chandra pairs, `CoinductionPreservesSurjections` means
that a lift of a surjective intertwiner to right adjoint values is
surjective whenever its square with the counits commutes.

`range_eq_ker` derives preservation of exactness at the middle term of
a pair of consecutive arrows. The lifted composite vanishes by uniqueness
in the adjunction. Restrict the first arrows to have codomain the kernels
of the second arrows. By `coinductionKernels` the restricted counit still
represents the right adjoint. The first arrow onto the kernel is surjective
by exactness, so the same is true of its lift.

For a cochain complex, `toCycles` is the preceding differential with
codomain the cycles, using the zero map from degree zero to its cycles
when there is no preceding term. Its image is the subspace of boundaries
in the cycle module. Given a termwise right adjoint complex, apply
`coinductionKernels` to the outgoing differential. Lift the projection
from cycles to the given cohomology module through this adjunction and
the right adjoint of the cohomology module. The lifted projection is
surjective, and `range_eq_ker` applied to `toCycles` and the projection
identifies its kernel with the boundaries. This proves
`IsRightAdjointComplex.cohomology` in every degree for modules in the
same universe as the terms of the complexes.
