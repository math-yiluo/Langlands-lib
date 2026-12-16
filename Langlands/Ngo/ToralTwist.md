# Twisting the Cartan and the Weyl quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §1.3.3, p. 11, obtains the quotient and the Weyl cover by twisting
with an outer torsor. The regular open is the complement of the full
root discriminant of §1.10, p. 20. The construction here allows the group
of frames $D$ to act through any homomorphism to the automorphisms of the
root datum. This permits a common torsor for two data with different actions.

For a scheme $S$ over a ring $R$, a right étale torsor $ρ$ for $D$ and an
action $a$ on the datum, `ToralTwist f ρ a` includes the two affine schemes
`space.bundle` and `base.bundle` over $S$. Their charts use the actions
`relativeSpaceAction` and `relativeBaseAction`, obtained by pulling back
`toralSpaceTransport` and `toralBaseTransport` along the structure map $f$.
The morphism `cover` has the split quotient formula in each frame.
`discriminant` takes values in the pullback of the affine line over $R$.
The target carries the trivial action, so its chart is the identity.

`discriminantMap` on the split quotient corresponds to sending the
polynomial variable to `rootDiscriminant`. Invariance follows by checking
this generator and using `invariantTransport_discriminant`. The proof of
`ToralTwist.exists_of_descent` assumes `AffineTwistStatement` and
`TwistMapStatement`. It applies the former to the pullbacks of the two
affine schemes, and the latter to the equivariant quotient and invariant
discriminant. `ToralTwist.regular` is the inverse image of the complement
of zero. `regular_chart` proves that its inverse image under any point in a
frame equals the inverse image of the original `toralRegular`, by composing
the discriminant chart with the projection and using the basic open formula.

`ToralTwistCoverStatement` concerns a finite reduced based root datum on
finite free lattices and an arbitrary scheme over a field satisfying
`GoodCharacteristic`. It asserts that the twisted quotient map is finite,
flat and surjective and is étale over `regular`. These geometric assertions
are stated without proof here. The group action and torsor structure over
the regular open require additional constructions.
