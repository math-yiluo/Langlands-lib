# The Hilbert action on a Harris multiplier-one constituent

The inverse of `harrisNormOneGroupChart` transports the action on a closed
multiplier-one invariant subspace to the Harris unitary matrix group.
`chartAction` uses the Hilbert structure induced by the ambient representation.
The joint action is continuous by restriction and unitarity follows from
unitarity on the norm-one slice. A closed invariant subspace for `chartAction`
embeds as a closed invariant subspace of the multiplier-one restriction.
Thus irreducibility of the constituent implies topological irreducibility of
`chartAction`.

The compact matrix group corresponds to `harrisCompactFactor`. The inclusion
of the constituent into the ambient space identifies the span of a compact
matrix orbit with the orbit span for this compact factor. Under the original
central character hypothesis, the factor and the original Harris centralizer
have the same finite vectors. This identifies the compact-finite vectors on
the constituent with the original finite vectors that lie in the constituent.

The pullback of Haar measure to the open multiplier-one subgroup pushes to
Haar measure on the matrix group. Restriction to this subgroup and change of
variables through the chart transfer the original \(L^p\) bound to the
constituent's compact-finite coefficients. Conversely, an \(L^p\) bound on the
chart for every pair of constituent Hilbert vectors transfers to the
multiplier-one subgroup. Haar uniqueness extends this bound to every Haar
measure on the subgroup. For a nonzero constituent of a representation with
central character and unitarity on the norm-one slice,
`hasLpCoefficients_of_normOneUnitary_submodule` then gives the bound on the
original compact-finite coefficients.
