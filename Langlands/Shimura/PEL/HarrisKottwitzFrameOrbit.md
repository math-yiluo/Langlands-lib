# Coordinates for the diagonal equivalence on pairs of frames

Given an injective away comparison \(\eta\), `awayTranslate` takes the
tame level orbit of \(u\mapsto\eta(u x^{-1})\). Equality for two coordinates
\(x,y\) is equivalent to membership of \(x^{-1}y\) in the ordinary level
attached to the opposite group level. Indeed, evaluating the equality of
representatives at one determines the underlying unit of the translating
element. The scalar inclusion into the extended algebra is injective, so
this unit determines the similitude. Conversely the opposite of the inverse
of \(x^{-1}y\) provides the required translation.

`RegularTripleOrbitalData.orbitOf_eq_iff_coordinates` applies this criterion
at the source level of a Hecke correspondence and applies
`shifted_periodTranslate_iff` at the residue prime. By `orbitOf_eq_iff`
the two pairs of conjugators have the same orbit exactly when one diagonal
element gives both the equality of tame level orbits and the equivalence of
shifted integrality tests. The shift can be any common nonnegative integer.
The result concerns the coordinate orbits themselves.
