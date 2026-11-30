# Locally embeddable unitary tori of prescribed norm

The theorem `Langlands.CentralSimple.numberFieldUnitaryNormTorus` proves
`Langlands.CentralSimple.NumberFieldUnitaryNormTorusStatement.{u}` at every universe `u`.

It applies `numberFieldUnitaryNormTorusReduction` to the local embedding theorem at
almost all places, the existence of regular local unitary solutions, the unitary
root-neighborhood theorem, and the existence of a place with a coefficient neighborhood
forcing irreducibility. The reduction approximates the local polynomials and imposes the
conjugate-reciprocal relation by symmetrizing the coefficients. The resulting irreducible
polynomial defines the field with involution. Its root has the prescribed norm. The
local embeddings come from unitary roots at the exceptional places and the almost-all-places
theorem elsewhere, including the auxiliary place. [Reduction](NumberFieldUnitaryNormTorusReduction.md)

This is the construction in the proof of Theorem 6.28 of Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), printed pp. 363–366 (PDF pp. 373–376),
`platonov-rapinchuk-1994-algebraic-groups-number-theory`. The auxiliary-place argument
uses a single split place with an irreducibility neighborhood for one component of the
completed polynomial.
