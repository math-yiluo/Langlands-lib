# Pure rational unipotent orbital representatives

For the unipotent terms in Arthur, *A stable trace formula II. Global
descent formulas*, §1, (1.4), we need rational representatives with
semisimple part $1$. `RationalOrbit.pure` supplies such a representative
for every rational unipotent point of a component, for any central
character and any finite $S$ containing the infinite places. It takes
`UnipotentBoundedStatement` as an input for compact containment at
finite places.

The local unipotence required by `RationalOrbit.ofUnipotent` follows as
an algebraic lemma, `Component.Unipotent.localize`. Choose a closed
linear embedding over the ground field. After scalar extension and
transport by the inverse of the localization isomorphism it is still a
closed embedding. The matrix of the localized point in it is obtained
by applying the field map entrywise, so its difference from the identity
is nilpotent. `PolynomialPowers.of_embedding` lifts the binomial family
of matrix powers through this embedding. The finite difference criterion
of `PolynomialPowers.unipotent` now applies to every local representation.
This argument requires only characteristic zero and works for arbitrary
field extensions with the specified component localization.

At each omitted place, which is finite, apply the local clause of
`UnipotentBoundedStatement` to the localized point. This gives precisely
`GlobalKGroup.BoundedOutside` and hence the remaining boundedness input
to `ofUnipotent`. Membership up to conjugacy in prescribed outside levels
is a separate condition.
