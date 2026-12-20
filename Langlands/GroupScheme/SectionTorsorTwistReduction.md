# The balanced product from commuting actions

`sectionTorsorTwist` proves `SectionTorsorTwistStatement` using
`FppfTorsor.twistedTorsorStatement` for the contracted product.

`sectionTorsorTwist_of_twist` reduces `SectionTorsorTwistStatement` to
`FppfTorsor.TwistedTorsorStatement`. It implements the object construction
for the action described in Ngô §2.2, p. 31.

Transpose the equivariant map on the torsor by the pullback adjunction.
Equivariance and the prescribed parameter give the hypotheses of
`sectionTorsorAction`. Write \(d\) for its commuting action. As the section
group is commutative, \(h,t\mapsto d(h^{-1},t)\) is again a left action.
The diagonal quotient for this inverse action identifies
\((hr,t)\) with \((r,d(h,t))\), giving exactly the required balance law.

The commuting action preserves the transposed map. Transposing back, the
original equivariant map is invariant under the inverse action and descends
by `TwistedTorsor.descend`. The parameter equation follows by precomposition
with the effective epimorphism from the product, where the descended map is
the original map on the second factor.
