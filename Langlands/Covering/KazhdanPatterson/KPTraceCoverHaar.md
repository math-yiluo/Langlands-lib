# Compatible Haar measures and Hilbert–Schmidt convolution

`kpTraceCoverIntegral` integrates right translation on the automorphic
quotient against a test function on the full covering group, using
`coverHaarMeasure`. For positive rank and a finite coefficient group
killed by the covering degree, `exists_kpTraceCoverIntegral_hilbertSchmidt`
selects a standard parabolic family and lifts of its radicals. It assumes
the rational splitting, local topology hypotheses and a finite nonzero
right invariant quotient measure. A bounded linear operator from a complex
Hilbert space into this quotient $L^2$ space is Hilbert–Schmidt if each
output is such an integral for one fixed smooth cover test and some input
vector with cuspidal pointwise convolution for those lifts. The input vector
may vary with the argument of the operator.

The measure argument derives the normalizations needed for the quotient
convolution kernel. The automorphic subgroup is the inverse image of the
discrete rational subgroup modulo the lifted split centre. This proves
closedness and makes the kernel open in the subgroup. Conjugation preserves
the determinant norm, which identifies this kernel with the lifted scalar
section. Thus the kernel is central. A compact neighborhood of the identity
inside the centre has positive finite mass. Its left and right translates
by any fixed element coincide, so the modular character is trivial.
Unimodularity of the full cover follows from `adelicHaarUnimodularity` by
the open projection with finite kernel.

`compatibleMeasureExists` gives an initial quotient measure. By
`exists_pos_smul_eq_of_rightInvariant_quotient` the prescribed measure is
a positive multiple of it. Multiplying the subgroup Haar measure by the
reciprocal restores the integral formula. Use the identity matrix
representation of the general linear group scheme and its smooth
differential calculus. Then `kpTrace_automorphic_mass` and
`hasSmoothCuspidalImage_convolution` supply the growth and smoothness
hypotheses of `exists_kpTraceCoverSmoothing`.
