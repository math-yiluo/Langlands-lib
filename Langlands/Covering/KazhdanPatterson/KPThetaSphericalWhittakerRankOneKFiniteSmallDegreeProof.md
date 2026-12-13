# Spherical Whittaker rank one in degrees one and two

`kpThetaSphericalWhittakerRankOneKFiniteSmallDegree` proves
`KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeStatement` in every field
universe. It treats the degree-at-most-two case of the spherical factorization
argument in Kazhdan and Patterson, *Metaplectic forms*, §II.2, proof of
Theorem II.2.5(b), p. 126.

The proof applies `kpThetaSphericalWhittakerRankOneKFiniteOfDyadic` to
`kpQuadraticExceptionalWhittakerUpperBound`. The latter gives the local
multiplicity bound for the double cover of GL₂ in residual characteristic
two. This is the only additional local bound the reduction needs. The
reduction obtains a common line of forms from the local bounds on the
selected tensor factors and uses the given residue limits to justify the
Whittaker integral on compact-finite vectors. The conclusion allows the
common form to vanish.
