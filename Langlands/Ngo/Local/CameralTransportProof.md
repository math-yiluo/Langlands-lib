# Transporting a class between two tame covers

`Langlands.Ngo.Local.cameralTransport` proves `CameralTransportStatement`.
The automorphism on inertia coinvariants is the multiplicative version
of the quotient representation at the coset of the lift. Evaluation
on representatives gives the formula by definition. Equality of
cosets gives equality of the actions, and surjectivity of the
coinvariant projection gives uniqueness.

For the semilinear comparison choose arbitrary compatible rotations
on the two sides, with primitive roots \(\zeta,\zeta'\). Lift the
target generator to a source element using the two intertwining
conditions. Its action on the source field is a power \(\sigma^a\)
of the chosen source rotation. Since the Weyl action factors through
the field action, its action on characters is the same power of
the source character action.

The key equality in `tame_semilinear_eigenvalue` is
\(\zeta'=k(\zeta)^a\). Indeed the source parameter has order one
after transport by \(H\), by `tameOrder_transport`. On this element
the target rotation multiplies the leading coefficient by \(\zeta'\).
The power formula for the source parameter and compatibility of
\(H\) with power series give the multiplier \(k(\zeta)^a\). Cancel
the leading coefficient, a unit. Since both roots are primitive of
the same order, \(a\) is coprime to the degree.

Apply `centreEquivariance` with this power. It supplies the maps on
both sets of coinvariants, the characters of the centre and the
auxiliary image, together with compatibility on torsion and on the
central image. Lift the source class to a cocharacter \(y\).
`tameTransport` transports its defining relation, and adjointness
identifies the new pairing with the pairing against \(d(y)\).
The reverse implication of `HasCameralClass` on the target gives
the assertion for the transported class.
