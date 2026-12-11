# Common Weil normalization of the slice kernel trace measures

The definitions `FiniteTwistTraceCylinders.sliceKernelTraceHaar` and
`FiniteTwistTraceCylinders.twistSliceKernelTraceHaar` transport the products of
real special unitary trace Haar and normalized finite kernel Haar to the two
adelic norm-multiplier slice kernels. The transport uses the splitting of the
slice kernel into its real and finite factors.

The theorem `FiniteTwistTraceCylinders.exists_common_smul_sliceKernelTraceHaar`
compares these reference measures with the kernel measures in two Weil
factorizations using the same target Haar measure. It assumes open slice maps,
product slice Haar measures with real trace densities one, and finite trace
products with common local factors and residue one. The local factors are
nonzero on the exceptional set and normalize the original order masses to one
elsewhere. Under these assumptions the two Weil kernel measures are positive
scalar multiples of their respective reference measures with the same scalar.

The local exponential charts send zero to the identity, so each matched finite
cylinder contains the identity. The finite cylinder mass formula gives positive
finite kernel fiber masses there and expresses the other fiber masses using the
same central factor. Haar uniqueness supplies an individual scalar on each
kernel product. The common finite central factor and the real trace box ratio
comparison in `SimilitudeSliceTraceWeilScaling` equate these scalars. Transporting
back through the two kernel splittings yields the stated normalization.
