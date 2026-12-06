# The degree-zero nilpotent orbital distributions

`nilpotentOrbitalDegree` is the difference of the dimensions of the
algebra and the associative centralizer of an element.

`exists_nilpotentOrbitalDegree` applies Harish-Chandra's homogeneity of
nilpotent orbital integrals to a nilpotent orbital distribution on a
finite-dimensional semisimple algebra over a characteristic-zero
nonarchimedean local field. For the square dilation of the test, the
homogeneity degree is the codimension of the algebra centralizer.

If that codimension is zero, the centralizer is the whole algebra. Its
nilpotent element therefore lies in the centre of a semisimple algebra
and equals zero by `eq_zero_of_isNilpotent_of_commute`. The orbital
distribution at zero is evaluation there multiplied by the real-valued
total mass of the quotient measure, as computed by
`orbitalDistribution_zero_apply`.

The degree is the homogeneity degree of
`lieAlgebraNilpotentOrbitalHomogeneity`. The zero-degree case supplies the
point evaluation that enters the constant term of a nilpotent germ
expansion.
