# Special unitary counts over quadratic residue algebras

A finite algebra of size $q^2$ over a field of size $q$ with a linear
involution admitting a unit difference is either a quadratic field with
conjugation or a split algebra with exchange.

Write $c$ for the involution and choose $\tau$ with $\tau-c(\tau)$ a unit.
The sign `quadraticResidueSign` is $-1$ for a field and $1$ otherwise.
For every nondegenerate Hermitian form in dimension $m=n+1$,
`normalizedFiniteGroupOrder_quadraticResidue` identifies the order of its
special unitary group divided by $q^{m^2-1}$ with
`specialUnitaryEulerVolume` at this sign.

This follows from the two finite group counts in `SpecialUnitaryResidueVolume`
and `SpecialUnitaryResidueProduct`. In the field case the cardinality forces
degree two. The unit difference excludes the identity automorphism, so
`conjugation_unique` identifies the involution. Otherwise, quotient by a
nonzero maximal ideal. The residue field has strictly fewer than $q^2$
elements and hence degree one, giving a projection $p$ onto the base field.
The two coordinates $p$ and $p\circ c$ separate $\tau$. Linear interpolation
in $\tau$ gives arbitrary pairs of values and equality of cardinalities gives
injectivity. This supplies the split coordinates for the special linear count.
