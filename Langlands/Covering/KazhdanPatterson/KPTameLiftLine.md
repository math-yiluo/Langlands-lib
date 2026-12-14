# Sphericity of every lift of a spherical cuspidal component

`HasTameLine` asks for a twisted local model of the given quotient
subspace at a tame finite place. The model must be irreducible,
admissible and isotypic in the sense of `IsKPL2RightTranslationIsotypic`,
with one-dimensional fixed space for the normalized integral splitting.

Suppose $r>0$ and Mezo's first assumption holds in rank $r+1$.
`hasTameLine_of_lift` considers a cuspidal realization admitting a
spherical lift parameter at the place. For any quotient subspace
satisfying the finite-place global lift relation to that realization,
its witnessing character lift can be viewed using the normalized
tame topology by `change_split`. The last standard scalar of the
spherical parameter is nonzero. By `hasTameLiftParameter_iff_scalars`
and `kpLinearLiftCharacter_eq` this scalar equals the distribution
of the witnessing lift on a test in the integral Hecke corner. If the
fixed space were zero the distribution would vanish there. Thus the
fixed space is nonzero, and `kpTameSphericalFixedLine` gives dimension
one.

`hasTameLine_cuspidal` obtains the spherical parameter from
`hasTameLiftParameter_cuspidal` for each place outside the selected
set of a spherical cuspidal family, given bicontinuous completion
identifications at that place and a uniformizer. Neither result
requires a nonzero trace weight for the quotient subspace.
