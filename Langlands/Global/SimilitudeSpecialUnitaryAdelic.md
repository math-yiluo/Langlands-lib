# Special unitary quotients in the similitude covolume factorization

Let \(F\) be the fixed field of the involution on the center \(E\) of the
rational simple algebra. The kernel schemes of the norm-multiplier maps
are Weil restrictions from \(F\) of the special unitary groups attached to
the involution and its hermitian twist.

`normMultiplierSliceKernelSpecialUnitaryEquiv` and
`twistNormMultiplierSliceKernelSpecialUnitaryEquiv` identify the two
topological kernels on the similitude slices with the corresponding
special unitary groups over \(\mathbb A_F\). The construction composes the
inverse of the slice kernel comparison in `SimilitudeSliceKernel`, the
adelic map induced by the kernel scheme isomorphism in
`SimilitudeConnectedKernels`, and the adelic Weil restriction equivalence
in `AdelicWeilTopology`. Each comparison carries the principal rational
subgroup onto the next principal subgroup, yielding homeomorphisms of
the left quotients.

`rationalNormMultiplierSlice_covolume_specialUnitary_factorizations` applies
these comparisons to `rationalNormMultiplierSlice_covolume_factorizations`.
The pushforwards of the Weil kernel Haar measures are Haar over
\(\mathbb A_F\). The pushforwards on the left quotients retain
compatibility with counting measure on the \(F\)-rational subgroups.
Their masses are preserved since the preimage of the whole quotient
under each comparison is the whole source quotient. The two
factorizations therefore use these special unitary quotient masses and
one common torus quotient mass.
