# Reduction of similitude covolumes to special unitary trace covolumes

`FiniteTwistTraceCylinders.specialUnitaryTraceHaar` and
`FiniteTwistTraceCylinders.twistSpecialUnitaryTraceHaar` transport the reference
trace measures from the two adelic norm-multiplier slice kernels to the
adelic special unitary groups over the fixed field.

`FiniteTwistTraceCylinders.covolume_eq_of_specialUnitaryTrace` assumes that
compatible counting quotients of these two reference measures have equal
total mass. It proves equality of the counting quotient masses for any
trace-compatible pair of similitude slice Haar measures.

The proof uses the normalized local trace products as a benchmark pair.
`exists_common_smul_sliceKernelTraceHaar` gives a common positive scalar
for their Weil kernel measures. Transport and uniqueness of compatible
quotient measures give the same scalar for the special unitary quotient
measures. The quotient factorization for the norm multiplier contributes a
common quotient mass on the target, so the benchmark masses agree.
`AreTraceCompatible.covolume_eq_iff` transfers the equality to the given
pair.
