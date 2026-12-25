# Proof of the comparison with the proper Levi sum

`properSliceSeparation` proves `ProperSliceSeparationStatement` using the inputs in its hypotheses. It first applies the restricted test theorem to obtain integrability on the group and on the zero fibre, and Fourier regularity. The zero tensor gives compactness of the outside group even for an empty family of tests.

`preservesSubgroups` uses the group scheme automorphism in `ProperFamily.geometric` to transport the split central subgroup and the rational subgroup. Each lifted fixed height belongs to that centre and is fixed by the automorphism. The condition `Datum.fixed` makes its character value one. The induced slice result therefore gives triviality of the lifted action on every source space, as well as separability.

Apply the separation on the normalized action with the two frequency estimates and the constructed `ProperFamily.terms`. Its zero-fibre operator is the integrated operator for the split test restricted to height zero. This allows the canonical transfer theorem to move the split character to the test and translate the spectral labels.

Finally the proper remainder identification, specialized first to the zero function at zero frequency, gives the transfer and standard conditions on the constructed operators independently of the test family. Applied at each actual test and frequency it gives the equality of the proper integrand with `ProperFamily.mwSum` for any operators meeting those conditions. The selection on the constructed terms is already the required one. Congruence of integrals replaces the remainder in the canonical separation by this sum.
